module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DedekindDomain.Different
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
public import TruthMines.EuclideanNumberFields.UniverseTransfer

/-!
# Uniform ERH Degree-One and Splitting-Prime Upper Bounds via Weil Positivity & Borel–Carathéodory

This module proves an explicit, field-uniform upper bound on the degree-one prime count
`∑_{p ≤ x} #(ones F p)` and the completely split prime count `#{p ≤ x : Splits F p}` of an
arbitrary algebraic number field `F`, with explicit dependence on `[F : ℚ]` (`Module.finrank ℚ F`)
and `Real.log |(NumberField.discr F).natAbs|`, unconditionally from
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`.

## Proof Architecture

1. **Exact Adelic Functional-Equation Multiplier (`discFactor_le_natAbs_discr`, `Z_standard_neg_one`)**:
   Evaluates the local Fourier transform `Thesis.hat ((1 : Hecke F).standard)` at all real, complex,
   and finite places of `F`, relates the local dual-ball volume factor `localDiscFactor w` to
   `differentIdeal ℤ (𝓞 F)` via `(integralBasis F).traceDual` and `NumberField.absNorm_differentIdeal`,
   and deduces `‖Z_F (-1 + y * I)‖ ≤ ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) * Z_F 2`.
2. **Uniform Strip Convexity Bound (`norm_poleRemovedZeta_le_of_strip`)**:
   Combines a three-height rectangle maximum-modulus bound on `raw (thetaStar std) 1 a₀` with
   Hadamard's three-lines theorem (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`)
   on `[-1, 2]` and Deligne's reflection formula (`Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add`) to
   bound the entire pole-removed Dedekind zeta continuation `g_F` across `1 / 2 < s.re ≤ 4`.
3. **Borel–Carathéodory Log-Derivative Bound (`norm_logDeriv_poleRemovedZeta_le`)**:
   Uses `dedekindZeta_criticalLine F` to guarantee `g_F s ≠ 0` on `{s : ℂ | 1 / 2 < s.re}`, constructs
   a holomorphic branch of `log (g_F (c + ·) / g_F c)` on `Metric.ball 0 (3 / 2 - δ / 2)` via
   `DifferentiableOn.isExactOn_ball`, and applies `Complex.borelCaratheodory_zero` together with
   Cauchy's derivative estimate to bound `‖logDeriv g_F z‖` on `1 / 2 + δ ≤ z.re ≤ 2`.
4. **Shifted Gaussian Contour Explicit Formula & Uniform Splitting-Prime Bound
   (`degreeOne_prime_log_sum_le_of_erh`, `degreeOne_primes_count_le_of_erh`,
   `completelySplit_primes_count_le_of_erh`)**:
   Shifts `F_clean z * Gaussian.kernel 1 t z` to `Re z = 1 / 2 + 1 / log X` (`X = e * x`) via
   `Rectangle.residues` (crossing only the simple pole at `z = 1` of residue `1`, with zero nontrivial
   zeros crossed!) and integrates `e^t` over `t ∈ [0, log X]`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TruthMines.EuclideanNumberFields

open scoped Classical BigOperators Real Topology ComplexConjugate FourierTransform nonZeroDivisors
open scoped Pointwise
open Filter MeasureTheory Set Metric NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Prime.PIT
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes
open TruthMines.Core.NumberTheory.Transcendence

/-! ## Section 1: Adelic Dual-Ball Discriminant Factor and Functional Equation on `Re s = -1` -/

/-- Choice of local dual-ball radius unit `a_w` at a finite place `w : FinPlace F`, satisfying
`(Place.fin w).dualBall = Metric.closedBall 0 ‖(dualRadiusUnit w).val‖`. -/
private def dualRadiusUnit {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    (Place.fin w).Completionˣ :=
  (Place.exists_dual_radius w).choose

private lemma dualBall_eq_closedBall_dualRadiusUnit {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) :
    (Place.fin w).dualBall = Metric.closedBall 0 ‖(dualRadiusUnit w).val‖ :=
  (Place.exists_dual_radius w).choose_spec

/-- Local inverse-different module factor `(Place.fin w).moduleCharacter (dualRadiusUnit w) ≥ 1`. -/
private def localDiscFactor {F : Type*} [Field F] [NumberField F] (w : FinPlace F) : ℝ :=
  (Place.fin w).moduleCharacter (dualRadiusUnit w)

private lemma one_le_norm_dualRadiusUnit {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    1 ≤ ‖(dualRadiusUnit w).val‖ := by
  have h1 : (1 : (Place.fin w).Completion) ∈ (Place.fin w).dualBall :=
    Place.closedBall_subset_dualBall w (by simp)
  rw [dualBall_eq_closedBall_dualRadiusUnit w, Metric.mem_closedBall, dist_zero_right, norm_one] at h1
  exact h1

private lemma one_le_localDiscFactor {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    1 ≤ localDiscFactor w := by
  dsimp [localDiscFactor]
  rw [Place.moduleCharacter_def]
  exact one_le_pow₀ (one_le_norm_dualRadiusUnit w)

private lemma localDiscFactor_pos {F : Type*} [Field F] [NumberField F] (w : FinPlace F) :
    0 < localDiscFactor w :=
  zero_lt_one.trans_le (one_le_localDiscFactor w)

private lemma eventually_localDiscFactor_eq_one (F : Type*) [Field F] [NumberField F] :
    ∀ᶠ w : FinPlace F in cofinite, localDiscFactor w = 1 := by
  filter_upwards [Place.eventually_dualBall (K := F)] with w hw
  have heq : Metric.closedBall (0 : (Place.fin w).Completion) ‖(dualRadiusUnit w).val‖ =
      Metric.closedBall 0 1 :=
    (dualBall_eq_closedBall_dualRadiusUnit w).symm.trans hw
  have hle1 : ‖(dualRadiusUnit w).val‖ ≤ 1 := by
    have hmem : (dualRadiusUnit w).val ∈
        Metric.closedBall (0 : (Place.fin w).Completion) ‖(dualRadiusUnit w).val‖ := by
      simp
    rw [heq, Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem
  have hnorm1 : ‖(dualRadiusUnit w).val‖ = 1 :=
    le_antisymm hle1 (one_le_norm_dualRadiusUnit w)
  dsimp [localDiscFactor]
  rw [Place.moduleCharacter_def, hnorm1, one_pow]

private lemma finiteMulSupport_localDiscFactor (F : Type*) [Field F] [NumberField F] :
    Function.HasFiniteMulSupport (localDiscFactor (F := F)) :=
  eventually_localDiscFactor_eq_one F

/-- Global adelic dual-ball factor `∏ᶠ w : FinPlace F, localDiscFactor w`. -/
private def discFactor (F : Type*) [Field F] [NumberField F] : ℝ :=
  ∏ᶠ w : FinPlace F, localDiscFactor w

private lemma one_le_discFactor (F : Type*) [Field F] [NumberField F] :
    1 ≤ discFactor F :=
  one_le_finprod fun w => one_le_localDiscFactor w

private lemma discFactor_pos (F : Type*) [Field F] [NumberField F] :
    0 < discFactor F :=
  zero_lt_one.trans_le (one_le_discFactor F)

/-- Every dual basis element `(integralBasis F).traceDual i` belongs to
`FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)`. -/
private lemma traceDual_mem_fractionalIdeal_dual_one {F : Type*} [Field F] [NumberField F]
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    (integralBasis F).traceDual i ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha
  have hb_sum : b = ∑ j, ((RingOfIntegers.basis F).repr b j) • (RingOfIntegers.basis F j) :=
    ((RingOfIntegers.basis F).sum_repr b).symm
  have ha_sum :
      (algebraMap (𝓞 F) F b) =
        ∑ j, (((RingOfIntegers.basis F).repr b j : ℤ) : ℚ) • (integralBasis F j) := by
    conv_lhs => rw [hb_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, ← integralBasis_apply, ← Int.cast_smul_eq_zsmul ℚ]
  rw [ha_sum, map_sum]
  refine ⟨∑ j, (RingOfIntegers.basis F).repr b j * (if j = i then 1 else 0), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul]
  congr 1
  have hdual := (integralBasis F).trace_traceDual_mul i j
  simpa [Algebra.traceForm_apply, eq_comm] using hdual

/-- At every finite place `w : FinPlace F`, `localDiscFactor w` is bounded above by the local
different-ideal norm contribution `(Ideal.absNorm w.asIdeal : ℝ) ^ e_w`. -/
private lemma localDiscFactor_le_differentIdeal_factor {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) :
    localDiscFactor w ≤
      (Ideal.absNorm w.asIdeal : ℝ) ^
        (FractionalIdeal.count F w
          ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)).toNat := by
  let 𝔇 : Ideal (𝓞 F) := differentIdeal ℤ (𝓞 F)
  have h𝔇_ne : 𝔇 ≠ ⊥ := differentIdeal_ne_bot
  let frac𝔇 : FractionalIdeal (𝓞 F)⁰ F := (𝔇 : FractionalIdeal (𝓞 F)⁰ F)
  have hfrac𝔇_ne : frac𝔇 ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔇_ne
  let e_w : ℕ := (FractionalIdeal.count F w frac𝔇).toNat
  have he_cast : (e_w : ℤ) = FractionalIdeal.count F w frac𝔇 := by
    dsimp [e_w, frac𝔇]
    have hnn : 0 ≤ FractionalIdeal.count F w (𝔇 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.count_coe F w h𝔇_ne]
      exact Nat.cast_nonneg _
    exact Int.toNat_of_nonneg hnn
  -- Choose `d ∈ 𝔇` with `d ∉ w.asIdeal ^ (e_w + 1)` so `w.ord d ≤ e_w`
  have hnot_le : ¬ (𝔇 ≤ w.asIdeal ^ (e_w + 1)) := by
    intro hle
    have hdvd : w.asIdeal ^ (e_w + 1) ∣ 𝔇 := Ideal.dvd_iff_le.mpr hle
    rcases hdvd with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ ⊥ := fun h0 => h𝔇_ne (by rw [hQ, h0, Ideal.mul_bot])
    have hcount_eq :
        FractionalIdeal.count F w frac𝔇 =
          ((e_w + 1 : ℕ) : ℤ) + FractionalIdeal.count F w (Q : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp [frac𝔇]
      rw [hQ, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
        FractionalIdeal.count_mul F w
          (pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot))
          (FractionalIdeal.coeIdeal_ne_zero.mpr hQ_ne),
        FractionalIdeal.count_pow, FractionalIdeal.count_maximal, ite_eq_left rfl, mul_one]
      push_cast
      ring
    have hQ_nn : 0 ≤ FractionalIdeal.count F w (Q : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.count_coe F w hQ_ne]
      exact Nat.cast_nonneg _
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨d, hd_mem, hd_not_pow⟩ := hnot_le
  have hd_ne : d ≠ 0 := fun h0 => hd_not_pow (h0 ▸ (w.asIdeal ^ (e_w + 1)).zero_mem)
  have hdF_ne : (algebraMap (𝓞 F) F d) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) RingOfIntegers.coe_injective).mpr hd_ne
  let d_unit : Fˣ := Units.mk0 (algebraMap (𝓞 F) F d) hdF_ne
  have hord_le : w.ord (Place.algebraUnits (.fin w) d_unit) ≤ (e_w : ℤ) := by
    rw [FinPlace.ord_algebraUnits]
    have hspan_eq :
        FractionalIdeal.spanSingleton (𝓞 F)⁰ d_unit.val =
          ((Ideal.span ({d} : Set (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
      rfl
    rw [hspan_eq]
    by_contra hgt
    push Not at hgt
    have hge : ((e_w + 1 : ℕ) : ℤ) ≤
        FractionalIdeal.count F w ((Ideal.span ({d} : Set (𝓞 F)) : Ideal (𝓞 F)) :
          FractionalIdeal (𝓞 F)⁰ F) := by
      omega
    have hspan_ne : (Ideal.span ({d} : Set (𝓞 F)) : Ideal (𝓞 F)) ≠ ⊥ := by
      rwa [ne_eq, Ideal.span_singleton_eq_bot]
    let I_span : FractionalIdeal (𝓞 F)⁰ F :=
      ((Ideal.span ({d} : Set (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
    let I_pow : FractionalIdeal (𝓞 F)⁰ F :=
      ((w.asIdeal ^ (e_w + 1) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
    have hI_span_ne : I_span ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hspan_ne
    have hI_pow_ne : I_pow ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ w.ne_bot)
    let J_quot : FractionalIdeal (𝓞 F)⁰ F := I_span * I_pow⁻¹
    have hJ_ne : J_quot ≠ 0 := mul_ne_zero hI_span_ne (inv_ne_zero hI_pow_ne)
    have hJ_le_one : J_quot ≤ 1 := by
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hJ_ne]
      have hfac_le : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ FractionalIdeal.count F v J_quot ≤ 1 := by
        intro v
        have hv_nn : 0 ≤ FractionalIdeal.count F v J_quot := by
          dsimp [J_quot]
          rw [FractionalIdeal.count_mul F v hI_span_ne (inv_ne_zero hI_pow_ne),
            FractionalIdeal.count_inv]
          dsimp [I_span, I_pow]
          rw [FractionalIdeal.coeIdeal_pow,
            FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
          by_cases hv : (w : HeightOneSpectrum (𝓞 F)) = v
          · subst hv
            rw [ite_eq_left rfl, mul_one]
            linarith
          · rw [ite_eq_right hv, mul_zero, neg_zero, add_zero]
            exact FractionalIdeal.count_coe_nonneg F v _
        have htoNat : (FractionalIdeal.count F v J_quot : ℤ) =
            ((FractionalIdeal.count F v J_quot).toNat : ℤ) :=
          (Int.toNat_of_nonneg hv_nn).symm
        rw [htoNat, zpow_natCast]
        exact pow_le_one' FractionalIdeal.coeIdeal_le_one _
      have hsupp : Function.HasFiniteMulSupport
          (fun v : HeightOneSpectrum (𝓞 F) =>
            (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ FractionalIdeal.count F v J_quot) := by
        have hfin : {v : HeightOneSpectrum (𝓞 F) | FractionalIdeal.count F v J_quot ≠ 0}.Finite :=
          Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors J_quot)
        refine hfin.subset fun v hv => ?_
        intro h0
        apply hv
        dsimp only
        rw [h0, zpow_zero]
      rw [finprod_eq_prod _ hsupp]
      exact Finset.prod_le_one fun v _ => hfac_le v
    have hle_frac : I_span ≤ I_pow := by
      calc
        I_span = I_pow * J_quot := by
          dsimp [J_quot]
          rw [mul_comm I_span, ← mul_assoc, mul_inv_cancel₀ hI_pow_ne, one_mul]
        _ ≤ I_pow * 1 := mul_le_mul_right hJ_le_one I_pow
        _ = I_pow := mul_one I_pow
    have hle_id : Ideal.span ({d} : Set (𝓞 F)) ≤ w.asIdeal ^ (e_w + 1) :=
      (FractionalIdeal.coeIdeal_le_coeIdeal F).mp hle_frac
    exact hd_not_pow (hle_id (Ideal.mem_span_singleton_self d))
  -- Lower bound `w.abv d ≥ w.step ^ (- (e_w : ℤ))`
  have habv_d_ge : w.step ^ (-(e_w : ℤ)) ≤ w.abv (algebraMap (𝓞 F) F d) := by
    have hnorm_eq : w.abv (algebraMap (𝓞 F) F d) =
        ‖((Place.algebraUnits (.fin w) d_unit).val : (Place.fin w).Completion)‖ := by
      rw [Place.coe_algebraUnits, ← Place.abv_fin, Place.norm_algebraMap]
      rfl
    rw [hnorm_eq, w.norm_eq]
    exact zpow_le_zpow_right₀ w.one_lt_step.le (neg_le_neg hord_le)
  -- Bound `w.abv ((integralBasis F).traceDual i) ≤ w.step ^ (e_w : ℤ)` for every `i`
  have hdual_abv_le : ∀ i, w.abv ((integralBasis F).traceDual i) ≤ w.step ^ (e_w : ℤ) := by
    intro i
    have hmem_dual := traceDual_mem_fractionalIdeal_dual_one (F := F) i
    have h𝔇_eq : frac𝔇 = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
      dsimp [frac𝔇, 𝔇]
      exact coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
    have hprod_mem :
        (algebraMap (𝓞 F) F d) * (integralBasis F).traceDual i ∈
          (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hd_frac : (algebraMap (𝓞 F) F d) ∈ frac𝔇 :=
        FractionalIdeal.mem_coeIdeal_of_mem (𝓞 F)⁰ hd_mem
      have hmul_one :
          frac𝔇 * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
        rw [h𝔇_eq]
        exact inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
      rw [← hmul_one]
      exact FractionalIdeal.mul_mem_mul hd_frac hmem_dual
    obtain ⟨c_int, hc_int⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hprod_mem
    have habv_prod_le1 : w.abv ((algebraMap (𝓞 F) F d) * (integralBasis F).traceDual i) ≤ 1 := by
      rw [← hc_int]
      exact w.abv_le_one c_int
    rw [map_mul] at habv_prod_le1
    have hstep_pos : 0 < w.step ^ (-(e_w : ℤ)) := zpow_pos w.step_pos _
    have habv_d_pos : 0 < w.abv (algebraMap (𝓞 F) F d) := hstep_pos.trans_le habv_d_ge
    calc
      w.abv ((integralBasis F).traceDual i)
        ≤ (w.abv (algebraMap (𝓞 F) F d))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀' habv_d_pos]
          exact habv_prod_le1
      _ ≤ (w.step ^ (-(e_w : ℤ)))⁻¹ := inv_anti₀ hstep_pos habv_d_ge
      _ = w.step ^ (e_w : ℤ) := by rw [← zpow_neg, neg_neg]
  -- Bound `ArchPart.denomBound w ≤ w.step ^ e_w`
  have hdenom_le : ArchPart.denomBound w ≤ w.step ^ e_w := by
    dsimp [ArchPart.denomBound]
    have h1_le : (1 : ℝ) ≤ w.step ^ e_w := one_le_pow₀ w.one_lt_step.le
    refine max_le h1_le ?_
    refine ciSup_le fun i => ?_
    simpa [zpow_natCast] using hdual_abv_le i
  have ha_mem : (dualRadiusUnit w).val ∈ (Place.fin w).dualBall := by
    rw [dualBall_eq_closedBall_dualRadiusUnit w]
    simp
  have ha_norm_le : ‖(dualRadiusUnit w).val‖ ≤ w.step ^ e_w :=
    (Place.norm_le_of_mem_dualBall w _ ha_mem).trans hdenom_le
  dsimp [localDiscFactor]
  rw [Place.moduleCharacter_def, Place.deg_fin]
  calc
    ‖(dualRadiusUnit w).val‖ ^ w.deg
      ≤ (w.step ^ e_w) ^ w.deg := pow_le_pow_left₀ (norm_nonneg _) ha_norm_le _
    _ = (w.step ^ w.deg) ^ e_w := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (Ideal.absNorm w.asIdeal : ℝ) ^ e_w := by rw [w.step_pow_deg]

/-- Global upper bound `discFactor F ≤ (NumberField.discr F).natAbs`. -/
private lemma discFactor_le_natAbs_discr (F : Type*) [Field F] [NumberField F] :
    discFactor F ≤ ((NumberField.discr F).natAbs : ℝ) := by
  let 𝔇 : Ideal (𝓞 F) := differentIdeal ℤ (𝓞 F)
  have h𝔇_ne : 𝔇 ≠ ⊥ := differentIdeal_ne_bot
  let frac𝔇 : FractionalIdeal (𝓞 F)⁰ F := (𝔇 : FractionalIdeal (𝓞 F)⁰ F)
  have hfrac𝔇_ne : frac𝔇 ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔇_ne
  let g : FinPlace F → ℝ := fun w =>
    (Ideal.absNorm w.asIdeal : ℝ) ^ (FractionalIdeal.count F w frac𝔇).toNat
  have hg_supp : Function.HasFiniteMulSupport g := by
    have hfin : {v : HeightOneSpectrum (𝓞 F) | FractionalIdeal.count F v frac𝔇 ≠ 0}.Finite :=
      Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors frac𝔇)
    refine hfin.subset fun w hw => ?_
    change ¬ g w = 1 at hw
    intro h0
    apply hw
    dsimp [g]
    rw [h0]
    simp
  have hle_prod : discFactor F ≤ ∏ᶠ w : FinPlace F, g w :=
    finprod_le_finprod₀ (finiteMulSupport_localDiscFactor F)
      (fun w => (localDiscFactor_pos w).le) hg_supp
      (fun w => localDiscFactor_le_differentIdeal_factor w)
  -- Evaluate `∏ᶠ w, g w = Ideal.absNorm 𝔇 = (NumberField.discr F).natAbs`
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hg_supp.toFinset
  have hprod_S : (∏ᶠ w : FinPlace F, g w) = ∏ w ∈ S, g w :=
    finprod_eq_prod_of_mulSupport_subset g fun w hw => hg_supp.mem_toFinset.mpr hw
  have hfac_frac := FractionalIdeal.finprod_heightOneSpectrum_factorization' F hfrac𝔇_ne
  have hsupp_fac :
      Function.mulSupport
          (fun v : HeightOneSpectrum (𝓞 F) =>
            (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ FractionalIdeal.count F v frac𝔇) ⊆
        (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    rw [Finset.mem_coe]
    refine hg_supp.mem_toFinset.mpr ?_
    rw [Function.mem_mulSupport] at hv ⊢
    have hcount_ne : FractionalIdeal.count F v frac𝔇 ≠ 0 := by
      intro h0
      apply hv
      rw [h0, zpow_zero]
    have hnn : 0 ≤ FractionalIdeal.count F v frac𝔇 := by
      dsimp [frac𝔇]
      rw [FractionalIdeal.count_coe F v h𝔇_ne]
      exact Nat.cast_nonneg _
    have htoNat_pos : 0 < (FractionalIdeal.count F v frac𝔇).toNat := by omega
    dsimp [g]
    have hgt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact (one_lt_pow₀ hgt1 htoNat_pos.ne').ne'
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_fac] at hfac_frac
  have hcoe_finset_prod :
      (((∏ v ∈ S, v.asIdeal ^ (FractionalIdeal.count F v frac𝔇).toNat : Ideal (𝓞 F)) :
          FractionalIdeal (𝓞 F)⁰ F)) =
        ∏ v ∈ S, ((v.asIdeal ^ (FractionalIdeal.count F v frac𝔇).toNat : Ideal (𝓞 F)) :
          FractionalIdeal (𝓞 F)⁰ F) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons v T hv ih => rw [Finset.prod_cons, Finset.prod_cons, FractionalIdeal.coeIdeal_mul, ih]
  have h𝔇_prod_id :
      (∏ v ∈ S, v.asIdeal ^ (FractionalIdeal.count F v frac𝔇).toNat) = 𝔇 := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    dsimp only
    rw [hcoe_finset_prod]
    refine Eq.trans ?_ hfac_frac
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [FractionalIdeal.coeIdeal_pow]
    have hnn : 0 ≤ FractionalIdeal.count F v frac𝔇 := by
      dsimp [frac𝔇]
      rw [FractionalIdeal.count_coe F v h𝔇_ne]
      exact Nat.cast_nonneg _
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  have hnorm_eq :
      (∏ w ∈ S, g w) = ((NumberField.discr F).natAbs : ℝ) := by
    have h𝔇_def : differentIdeal ℤ (𝓞 F) = 𝔇 := rfl
    rw [← NumberField.absNorm_differentIdeal F (𝓞 F), h𝔇_def, ← h𝔇_prod_id, map_prod]
    push_cast
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow, Nat.cast_pow]
  linarith [hle_prod, hprod_S, hnorm_eq]

/-- Self-duality of `(1 : Hecke F).standard` at every infinite place `w : InfinitePlace F`. -/
private lemma hat_standard_inf {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) :
    Thesis.hat (1 : Hecke F).standard (.inf w) = (1 : Hecke F).standard (.inf w) := by
  change (Place.inf w).fourier ((1 : Hecke F).standard (.inf w)) =
    (1 : Hecke F).standard (.inf w)
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (Or.inl rfl)]
    funext x
    simp
  · rw [Hecke.standard_complex _ hw]
    have hfour := Place.Infinity.fourier_complex hw
      (fun z : ℂ => (Real.exp (-(2 * π) * ‖z‖ ^ 2) : ℂ))
    rw [hfour]
    funext x
    have hfg :
        (fun z : ℂ => (Real.exp (-(2 * π) * ‖z‖ ^ 2) : ℂ)) =
          fun z : ℂ => Complex.exp (-(2 * (π : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
      funext z
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hfg, fourier_gaussian_innerProductSpace (b := 2 * (π : ℂ))
      (by simp [Real.pi_pos])]
    have hfinrank : (Module.finrank ℝ ℂ : ℂ) = 2 := by
      have : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      exact_mod_cast this
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : ((π : ℂ) / (2 * (π : ℂ))) ^ ((Module.finrank ℝ ℂ : ℂ) / 2) = (1 / 2 : ℂ) := by
      rw [hfinrank, div_self two_ne_zero, Complex.cpow_one]
      field_simp [hpi_ne]
    rw [hdiv]
    -- Normalize the norm and exponent
    have hnorm_conj :
        ‖conj (Place.Infinity.equivComplex hw (2 * x))‖ =
          2 * ‖Place.Infinity.equivComplex hw x‖ := by
      rw [RCLike.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
    have hexp_eq :
        -((π : ℂ) ^ 2) * (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 /
            (2 * (π : ℂ)) =
          ((-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_conj]
      push_cast
      field_simp [hpi_ne]
    calc
      (2 : ℂ) * ((1 / 2 : ℂ) *
          Complex.exp (-((π : ℂ) ^ 2) *
            (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (π : ℂ))))
        = Complex.exp (-((π : ℂ) ^ 2) *
            (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (π : ℂ))) := by
          ring
      _ = Complex.exp ((-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
          rw [hexp_eq]
      _ = (Real.exp (-(2 * π) * ‖Place.Infinity.equivComplex hw x‖ ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]

/-- At every finite place `w : FinPlace F` and `t : ℂ`,
`localZeta (.fin w) (hat std (.fin w)) t = (localDiscFactor w)^(t - 1/2) * localZeta (.fin w) (std (.fin w)) t`. -/
private lemma localZeta_hat_standard_fin {F : Type*} [Field F] [NumberField F]
    (w : FinPlace F) (t : ℂ) :
    (1 : Hecke F).localZeta (.fin w) (Thesis.hat (1 : Hecke F).standard (.fin w)) t =
      ((localDiscFactor w : ℂ) ^ (t - (1 / 2 : ℂ))) *
        (1 : Hecke F).localZeta (.fin w) ((1 : Hecke F).standard (.fin w)) t := by
  have hstd : (1 : Hecke F).standard (.fin w) = (Place.fin w).basic := by
    rw [Hecke.standard, ite_eq_left Hecke.unramified_one]
  change (1 : Hecke F).localZeta (.fin w) ((Place.fin w).fourier ((1 : Hecke F).standard (.fin w))) t = _
  rw [hstd]
  let a := dualRadiusUnit w
  let vol0 : ℝ := (Place.fin w).dx.real (Metric.closedBall 0 1)
  have hfour :
      (Place.fin w).fourier (Place.fin w).basic =
        fun x => (vol0 : ℂ) * (Place.fin w).basic ((a⁻¹).val * x) := by
    funext x
    rw [Place.fourier_basic_fin w, dualBall_eq_closedBall_dualRadiusUnit w,
      Units.val_inv_eq_inv_val, Place.basic_scaled w a]
    by_cases hx : ‖x‖ ≤ ‖a.val‖
    · have hmem : x ∈ Metric.closedBall (0 : (Place.fin w).Completion) ‖a.val‖ := by
        simpa using hx
      rw [Set.indicator_of_mem hmem, ite_eq_left hx, mul_one]
    · have hnot : x ∉ Metric.closedBall (0 : (Place.fin w).Completion) ‖a.val‖ := by
        simpa using hx
      rw [Set.indicator_of_notMem hnot, ite_eq_right hx, mul_zero]
  -- Compute `vol0 ^ 2 * localDiscFactor w = 1`
  have hsmul_ball :
      a • Metric.closedBall (0 : (Place.fin w).Completion) 1 =
        Metric.closedBall 0 ‖a.val‖ := by
    ext x
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ‖a.val * y‖ ≤ ‖a.val‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hy
    · intro hx
      refine ⟨a.val⁻¹ * x, ?_, ?_⟩
      · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
        exact hx
      · change a.val * (a.val⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]
  have hvol_dual :
      (Place.fin w).dx.real (Place.fin w).dualBall = localDiscFactor w * vol0 := by
    rw [dualBall_eq_closedBall_dualRadiusUnit w, ← hsmul_ball, Measure.real,
      Place.dx_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((Place.fin w).moduleCharacter_pos a).le]
    rfl
  have hprod_vol : vol0 * (localDiscFactor w * vol0) = 1 := by
    rw [← hvol_dual]
    exact Place.dx_dualBall w
  have hvol0_nn : 0 ≤ vol0 := measureReal_nonneg
  have hvol0_eq : vol0 = (localDiscFactor w) ^ (-(1 / 2 : ℝ)) := by
    have hsq : vol0 ^ 2 = (localDiscFactor w)⁻¹ := by
      apply mul_right_cancel₀ (localDiscFactor_pos w).ne'
      rw [inv_mul_cancel₀ (localDiscFactor_pos w).ne']
      linarith [hprod_vol]
    have hrpow_sq : ((localDiscFactor w) ^ (-(1 / 2 : ℝ))) ^ 2 = (localDiscFactor w)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (localDiscFactor_pos w).le]
      norm_num
      exact Real.rpow_neg_one (localDiscFactor w)
    have hnn_rhs : 0 ≤ (localDiscFactor w) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (localDiscFactor_pos w).le _
    nlinarith [hsq, hrpow_sq]
  rw [hfour, Hecke.localZeta_mul, Hecke.localZeta_dilate, inv_inv,
    Hecke.localTwist_apply, Hecke.component_one]
  change (vol0 : ℂ) * (((1 : ℂ) * ((localDiscFactor w : ℝ) : ℂ) ^ t) * _) = _
  rw [one_mul, ← mul_assoc]
  congr 1
  rw [hvol0_eq, Complex.ofReal_cpow (localDiscFactor_pos w).le]
  have hne : ((localDiscFactor w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (localDiscFactor_pos w).ne'
  rw [← Complex.cpow_add _ _ hne]
  congr 1
  push_cast
  ring

/-- Functional equation of `Z (1 : Hecke F).standard 1` evaluated on `{s : ℂ | s.re < 0}`:
`Z std 1 s = (discFactor F) ^ (1 / 2 - s) * Z std 1 (1 - s)`. -/
private lemma Z_standard_of_re_lt_zero {F : Type*} [Field F] [NumberField F]
    {s : ℂ} (hs : s.re < 0) :
    Z (1 : Hecke F).standard (1 : Hecke F) s =
      ((discFactor F : ℂ) ^ ((1 / 2 : ℂ) - s)) *
        Z (1 : Hecke F).standard (1 : Hecke F) (1 - s) := by
  let ψ : Hecke F := 1
  have h1s : 1 < (1 - s).re := by simp; linarith
  have hfe := ψ.test_standard.Z_fe ψ s
  have hpsi_inv : ψ⁻¹ = ψ := inv_one
  rw [hfe, hpsi_inv]
  have hprod_std := ψ.test_standard.Z_hasProd ψ h1s
  have hprod_hat := ψ.test_standard.hat.Z_hasProd ψ h1s
  -- Ratio `R v = (localDiscFactor w) ^ ((1 - s) - 1/2)` at `.fin w`, `1` at `.inf w`
  let R : Place F → ℂ := fun v =>
    match v with
    | .inf _ => 1
    | .fin w => (localDiscFactor w : ℂ) ^ ((1 / 2 : ℂ) - s)
  let S₀ : Finset (FinPlace F) := (finiteMulSupport_localDiscFactor F).toFinset
  have hD_prod : discFactor F = ∏ w ∈ S₀, localDiscFactor w :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
      (finiteMulSupport_localDiscFactor F).mem_toFinset.mpr hw
  have hR_out : ∀ v : Place F, v ∉ S₀.image Place.fin → R v = 1 := by
    intro v hv
    cases v with
    | inf _ => rfl
    | fin w =>
      have hw_not : w ∉ S₀ := fun hw => hv (Finset.mem_image_of_mem _ hw)
      have hw1 : localDiscFactor w = 1 := by
        by_contra hne
        exact hw_not ((finiteMulSupport_localDiscFactor F).mem_toFinset.mpr hne)
      dsimp [R]
      rw [hw1, Complex.ofReal_one, Complex.one_cpow]
  have hR_hasProd : HasProd R (((discFactor F : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s)) := by
    have hprod_eq :
        (∏ v ∈ S₀.image Place.fin, R v) = ((discFactor F : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) := by
      rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h), hD_prod]
      dsimp [R]
      induction S₀ using Finset.cons_induction with
      | empty => simp
      | cons w T hw ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (localDiscFactor_pos w).le
            (Finset.prod_nonneg fun u _ => (localDiscFactor_pos u).le)]
    rw [← hprod_eq]
    exact hasProd_prod_of_ne_finset_one hR_out
  refine hprod_hat.unique ?_
  convert hR_hasProd.mul hprod_std using 1
  funext v
  cases v with
  | inf w =>
    dsimp [R]
    rw [one_mul, hat_standard_inf w]
  | fin w =>
    dsimp [R]
    rw [localZeta_hat_standard_fin w (1 - s)]
    have hexp : (1 - s) - (1 / 2 : ℂ) = (1 / 2 : ℂ) - s := by ring
    rw [hexp]

/-! ## Section 2: Uniform Convexity Bound on the Pole-Removed Dedekind Zeta Function -/

attribute [local instance] Thesis.assemblyStepLTheory

/-- Universal Euler-product base constant `exp (2 * ∑' n : ℕ, (n : ℝ) ^ (- (3 / 2 : ℝ))) ≥ 1`. -/
private def zetaThreeHalvesConst : ℝ :=
  Real.exp (2 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))

private lemma one_le_zetaThreeHalvesConst : 1 ≤ zetaThreeHalvesConst := by
  dsimp [zetaThreeHalvesConst]
  rw [Real.one_le_exp_iff]
  exact mul_nonneg zero_le_two (tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma zetaThreeHalvesConst_pos : 0 < zetaThreeHalvesConst :=
  zero_lt_one.trans_le one_le_zetaThreeHalvesConst

/-- Sum of `(v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))` across all finite places of `F` is at most
`[F : ℚ] * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))`. -/
private lemma tsum_finPlace_absNorm_rpow_neg_three_halves_le (F : Type*) [Field F] [NumberField F] :
    (∑' v : FinPlace F, (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      (Module.finrank ℚ F : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let f : FinPlace F → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))
  have hsum_nat : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum_primes : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hsum_nat.subtype Nat.Prime
  have hsum_fin : Summable f :=
    FinPlace.summable_absNorm F (by norm_num : (1 : ℝ) < 3 / 2)
  let eev : ((p : Nat.Primes) × ↥(pPlaces F p.val)) ≃ FinPlace F :=
    (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
      mem_pPlaces.trans Subtype.ext_iff.symm).trans
      (Equiv.sigmaFiberEquiv FinPlace.resPrime)
  have hhas_p :
      HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces F p.val, f v) (∑' v, f v) := by
    refine (eev.hasSum_iff.mpr hsum_fin.hasSum).sigma fun p => ?_
    rw [← Finset.sum_attach]
    exact hasSum_fintype _
  rw [← hhas_p.tsum_eq]
  have hle_each : ∀ p : Nat.Primes,
      (∑ v ∈ pPlaces F p.val, f v) ≤
        (Module.finrank ℚ F : ℝ) * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p
    have hterm : ∀ v ∈ pPlaces F p.val,
        f v ≤ (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro v hv
      have hp_eq : v.resPrime.val = p.val := mem_pPlaces.mp hv
      have hge : (p.val : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        rw [v.absNorm_eq, hp_eq]
        exact_mod_cast Nat.le_self_pow v.f_pos.ne' p.val
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
      exact Real.rpow_le_rpow_of_nonpos hp_pos hge (by norm_num)
    calc
      (∑ v ∈ pPlaces F p.val, f v)
        ≤ ∑ _v ∈ pPlaces F p.val, (p.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((pPlaces F p.val).card : ℝ) * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ F : ℝ) * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have : Fact p.val.Prime := ⟨p.prop⟩
          have hcard : ((pPlaces F p.val).card : ℝ) ≤ Module.finrank ℚ F := by
            exact_mod_cast card_pPlaces_le F p.val
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    (∑' p : Nat.Primes, ∑ v ∈ pPlaces F p.val, f v)
      ≤ ∑' p : Nat.Primes, (Module.finrank ℚ F : ℝ) * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hle_each hhas_p.summable (hsum_primes.mul_left _)
    _ = (Module.finrank ℚ F : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
        tsum_mul_left
    _ ≤ (Module.finrank ℚ F : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact hsum_primes.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) (fun _ => le_rfl) hsum_nat

/-- Upper bounds on `‖(1 : Hecke F).L ∅ s‖` and `‖((1 : Hecke F).L ∅ s)⁻¹‖` for `3 / 2 ≤ s.re`. -/
private lemma norm_L_one_and_inv_le_of_re_ge {F : Type*} [Field F] [NumberField F]
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖(1 : Hecke F).L ∅ s‖ ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) ∧
      ‖((1 : Hecke F).L ∅ s)⁻¹‖ ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by
  have hs1 : 1 < s.re := by linarith
  have hprod := (1 : Hecke F).L_empty_hasProd hs1
  have hne_L : (1 : Hecke F).L ∅ s ≠ 0 := (1 : Hecke F).L_ne_zero ∅ hs1
  have hprod_inv : HasProd (fun v : FinPlace F => (1 : Hecke F).eulerDen v s)
      (((1 : Hecke F).L ∅ s)⁻¹) := by
    unfold HasProd at hprod ⊢
    convert Tendsto.inv₀ hprod hne_L using 1
    ext T
    simp [Finset.prod_inv_distrib]
  let f : FinPlace F → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))
  have hf_sum : Summable f :=
    FinPlace.summable_absNorm F (by norm_num : (1 : ℝ) < 3 / 2)
  have hB : zetaThreeHalvesConst ^ (Module.finrank ℚ F) =
      Real.exp ((Module.finrank ℚ F : ℝ) * (2 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    dsimp [zetaThreeHalvesConst]
    rw [← Real.exp_nat_mul]
  have hexp_le :
      ∀ T : Finset (FinPlace F),
        Real.exp (2 * ∑ v ∈ T, f v) ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by
    intro T
    rw [hB, Real.exp_le_exp]
    have hT_le : (∑ v ∈ T, f v) ≤ ∑' v : FinPlace F, f v :=
      hf_sum.sum_le_tsum T (fun v _ => by dsimp [f]; positivity)
    have htot := tsum_finPlace_absNorm_rpow_neg_three_halves_le F
    linarith
  -- Bound each local Euler factor
  have hloc_le : ∀ v : FinPlace F,
      ‖((1 : Hecke F).eulerDen v s)⁻¹‖ ≤ Real.exp (2 * f v) ∧
        ‖(1 : Hecke F).eulerDen v s‖ ≤ Real.exp (2 * f v) := by
    intro v
    have hnorm_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      have : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast this
    have hnorm_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
    have hu_le_f : ‖((1 : Hecke F).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤ f v := by
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos, Complex.neg_re]
      refine (mul_le_of_le_one_left (by positivity) ((1 : Hecke F).norm_euler_le v)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    have hf_lt_half : f v ≤ 1 / 2 := by
      dsimp [f]
      have h1 : (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hnorm_ge2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
        have : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
        rw [← this]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      exact h1.trans h2
    have hf_nn : 0 ≤ f v := by dsimp [f]; positivity
    have hden_upper : ‖(1 : Hecke F).eulerDen v s‖ ≤ Real.exp (2 * f v) := by
      rw [Hecke.eulerDen]
      calc
        ‖(1 : ℂ) - ((1 : Hecke F).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖
          ≤ ‖(1 : ℂ)‖ + ‖((1 : Hecke F).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + f v := by rw [norm_one]; linarith
        _ ≤ 1 + 2 * f v := by linarith
        _ ≤ Real.exp (2 * f v) := Real.add_one_le_exp (2 * f v) |> fun h => by linarith
    have hden_lower : 1 - f v ≤ ‖(1 : Hecke F).eulerDen v s‖ := by
      have htri := norm_add_le ((1 : Hecke F).eulerDen v s)
        (((1 : Hecke F).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))
      have hsum1 : (1 : Hecke F).eulerDen v s +
          ((1 : Hecke F).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 := by
        simp [Hecke.eulerDen]
      rw [hsum1, norm_one] at htri
      linarith
    have hinv_upper : ‖((1 : Hecke F).eulerDen v s)⁻¹‖ ≤ Real.exp (2 * f v) := by
      rw [norm_inv]
      have hpos : 0 < 1 - f v := by linarith
      calc
        ‖(1 : Hecke F).eulerDen v s‖⁻¹ ≤ (1 - f v)⁻¹ := inv_anti₀ hpos hden_lower
        _ ≤ 1 + 2 * f v := by
            rw [inv_le_iff_one_le_mul₀ hpos]
            nlinarith
        _ ≤ Real.exp (2 * f v) := by linarith [Real.add_one_le_exp (2 * f v)]
    exact ⟨hinv_upper, hden_upper⟩
  constructor
  · refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod) ?_
    refine Eventually.of_forall fun T => ?_
    dsimp only [Function.comp_apply]
    calc
      ‖∏ v ∈ T, ((1 : Hecke F).eulerDen v s)⁻¹‖
        = ∏ v ∈ T, ‖((1 : Hecke F).eulerDen v s)⁻¹‖ := norm_prod _ _
      _ ≤ ∏ v ∈ T, Real.exp (2 * f v) := by
          gcongr with v _
          exact (hloc_le v).1
      _ = Real.exp (2 * ∑ v ∈ T, f v) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) := hexp_le T
  · refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod_inv) ?_
    refine Eventually.of_forall fun T => ?_
    dsimp only [Function.comp_apply]
    calc
      ‖∏ v ∈ T, (1 : Hecke F).eulerDen v s‖
        = ∏ v ∈ T, ‖(1 : Hecke F).eulerDen v s‖ := norm_prod _ _
      _ ≤ ∏ v ∈ T, Real.exp (2 * f v) := by
          gcongr with v _
          exact (hloc_le v).2
      _ = Real.exp (2 * ∑ v ∈ T, f v) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) := hexp_le T

/-- `‖Complex.Gamma s‖ ≤ Real.Gamma s.re` for all `0 < s.re`. -/
private lemma norm_complex_gamma_le_real_gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- Bound on `Z (1 : Hecke F).standard 1` along the vertical lines `Re s = 2` and `Re s = -1`. -/
private lemma norm_Z_standard_boundary_le {F : Type*} [Field F] [NumberField F] :
    (∀ z : ℂ, z.re = 2 →
      ‖Z (1 : Hecke F).standard (1 : Hecke F) z‖ ≤
        zetaThreeHalvesConst ^ (Module.finrank ℚ F)) ∧
    (∀ z : ℂ, z.re = -1 →
      ‖Z (1 : Hecke F).standard (1 : Hecke F) z‖ ≤
        ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
          zetaThreeHalvesConst ^ (Module.finrank ℚ F)) := by
  have h2 : ∀ z : ℂ, z.re = 2 →
      ‖Z (1 : Hecke F).standard (1 : Hecke F) z‖ ≤
        zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by
    intro z hz
    have hz_pos : 0 < z.re := by linarith
    have hinv_ne : (1 : Hecke F).invArch z ≠ 0 := (1 : Hecke F).invArch_ne hz_pos
    have hL := (1 : Hecke F).L_eq_arch_mul_Z hinv_ne
    have hZ_eq : Z (1 : Hecke F).standard (1 : Hecke F) z =
        ((1 : Hecke F).invArch z)⁻¹ * (1 : Hecke F).L ∅ z := by
      rw [hL, inv_mul_cancel_left₀ hinv_ne]
    rw [hZ_eq, norm_mul]
    have harch_le1 : ‖((1 : Hecke F).invArch z)⁻¹‖ ≤ 1 := by
      rw [Hecke.invArch, Finset.prod_inv_distrib, inv_inv, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [Hecke.gammaFactor]
      split
      · rw [Hecke.parityBit_one, Nat.cast_zero, add_zero, Complex.Gammaℝ_def, norm_mul]
        have hpi_le : ‖(π : ℂ) ^ (-z / 2)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
          have hre : (-z / 2).re = -1 := by simp [hz]
          rw [hre, Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
        have hgam_le : ‖Complex.Gamma (z / 2)‖ ≤ 1 := by
          have hre : (z / 2).re = 1 := by simp [hz]
          refine (norm_complex_gamma_le_real_gamma (by linarith)).trans ?_
          rw [hre, Real.Gamma_one]
        exact (mul_le_mul hpi_le hgam_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul]
        have h2pi_pos : 0 < 2 * π := by positivity
        have h2pi_le : ‖((2 : ℂ) * π) ^ (-z)‖ = (2 * π) ^ (-2 : ℝ) := by
          rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, hz]
        have hgam_le : ‖Complex.Gamma z‖ ≤ 1 := by
          refine (norm_complex_gamma_le_real_gamma (by linarith)).trans ?_
          rw [hz, Real.Gamma_two]
        rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, h2pi_le]
        have hval : π * (2 * (2 * π) ^ (-2 : ℝ)) = (2 * π)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2pi_pos.le,
            Real.rpow_natCast]
          field_simp [Real.pi_ne_zero]
        calc
          π * (2 * (2 * π) ^ (-2 : ℝ) * ‖Complex.Gamma z‖)
            = (π * (2 * (2 * π) ^ (-2 : ℝ))) * ‖Complex.Gamma z‖ := by ring
          _ = (2 * π)⁻¹ * ‖Complex.Gamma z‖ := by rw [hval]
          _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
              hgam_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    calc
      ‖((1 : Hecke F).invArch z)⁻¹‖ * ‖(1 : Hecke F).L ∅ z‖
        ≤ 1 * (zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul harch_le1 ((norm_L_one_and_inv_le_of_re_ge (by linarith)).1)
            (norm_nonneg _) zero_le_one
      _ = zetaThreeHalvesConst ^ (Module.finrank ℚ F) := one_mul _
  refine ⟨h2, fun z hz => ?_⟩
  have hlt0 : z.re < 0 := by linarith
  rw [Z_standard_of_re_lt_zero hlt0, norm_mul]
  have h1z_re : (1 - z).re = 2 := by simp [hz]; norm_num
  have hdisc_pow :
      ‖((discFactor F : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - z)‖ ≤
        ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (discFactor_pos F)]
    have hre : ((1 / 2 : ℂ) - z).re = 3 / 2 := by simp [hz]; norm_num
    rw [hre]
    exact Real.rpow_le_rpow (discFactor_pos F).le (discFactor_le_natAbs_discr F) (by norm_num)
  exact mul_le_mul hdisc_pow (h2 (1 - z) h1z_re) (norm_nonneg _) (by positivity)

/-- Hadamard three-lines convexity bound on the entire Tate numerator
`Tate.zeta (Tate.centered (thetaStar std) a) 1` across `-1 ≤ s.re ≤ 2`, uniformly for all
ideles `a` with `1 < moduleCharacter a ≤ Real.exp 3`. -/
private lemma norm_centered_zeta_le_of_strip {F : Type*} [Field F] [NumberField F]
    {a : Idele F} (ha_gt1 : 1 < Idele.moduleCharacter a)
    (ha_le : Idele.moduleCharacter a ≤ Real.exp 3)
    {s : ℂ} (hs_lo : -1 ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖Tate.zeta (Tate.centered (thetaStar (1 : Hecke F).standard) a) (1 : Hecke F) s‖ ≤
      ((1 + Real.exp 3) * (1 + (Real.exp 3) ^ 2)) *
        ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
        zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by
  let std := (1 : Hecke F).standard
  let zp := (1 : Hecke F).test_standard.zetaPair
  let num : ℂ → ℂ := Tate.zeta (Tate.centered (thetaStar std) a) (1 : Hecke F)
  have ha_ne1 : Idele.moduleCharacter a ≠ 1 := ha_gt1.ne'
  have hnum_diff : Differentiable ℂ num := fun z => (zp.center_analytic 1 a z).differentiableAt
  -- Connect `num z = Tate.denom 1 a z * Z std 1 z` on `z.re = 2` and `z.re = -1`
  have hnum_eq : ∀ z : ℂ, z.re ≠ 0 → z.re ≠ 1 →
      num z = Tate.denom (1 : Hecke F) a z * Z std (1 : Hecke F) z := by
    intro z hz0 hz1
    have hz_ne : (1 : Hecke F) = 1 → z ≠ 0 ∧ z ≠ 1 := fun _ =>
      ⟨fun h => hz0 (by simp [h]), fun h => hz1 (by simp [h])⟩
    have hden_ne : Tate.denom (1 : Hecke F) a z ≠ 0 :=
      mul_ne_zero (Tate.delta_ne 1 ha_ne1 hz0)
        (Tate.delta_ne 1 ha_ne1 (by simp; intro h; exact hz1 (by linarith)))
    have hraw_eq := zp.completed_eq_raw (1 : Hecke F) ha_ne1 z
    have hZ_an : AnalyticAt ℂ (Z std 1) z := (1 : Hecke F).test_standard.Z_analytic 1 z hz_ne
    have hraw_an : AnalyticAt ℂ (Tate.raw (thetaStar std) 1 a) z :=
      (zp.center_analytic 1 a z).div (Tate.denom_analytic 1 a z) hden_ne
    have heval : Z std (1 : Hecke F) z = Tate.raw (thetaStar std) (1 : Hecke F) a z :=
      mero_eval hZ_an.meromorphicNFAt hraw_an.meromorphicNFAt hraw_eq
    rw [heval, Tate.raw, Pi.div_apply]
    change num z = Tate.denom 1 a z * (num z / Tate.denom 1 a z)
    rw [mul_div_cancel₀ _ hden_ne]
  -- Bound `‖Tate.denom 1 a z‖` on `z.re = 2` and `z.re = -1`
  have hden_bound : ∀ z : ℂ,
      ‖Tate.denom (1 : Hecke F) a z‖ ≤
        (1 + (Idele.moduleCharacter a) ^ (-z.re)) *
          (1 + (Idele.moduleCharacter a) ^ (1 - z.re)) := by
    intro z
    rw [Tate.denom, norm_mul]
    have hdelta : ∀ w : ℂ,
        ‖Tate.delta (1 : Hecke F) a w‖ ≤ 1 + (Idele.moduleCharacter a) ^ (-w.re) := by
      intro w
      rw [Tate.delta]
      calc
        ‖(1 : ℂ) - (1 : Hecke F).zetaTwist w a⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖(1 : Hecke F).zetaTwist w a⁻¹‖ := norm_sub_le _ _
        _ = 1 + (Idele.moduleCharacter a⁻¹) ^ w.re := by rw [norm_one, Hecke.norm_zetaTwist]
        _ = 1 + (Idele.moduleCharacter a) ^ (-w.re) := by
            rw [map_inv, Real.inv_rpow (Idele.moduleCharacter_pos a).le, Real.rpow_neg
              (Idele.moduleCharacter_pos a).le]
    refine mul_le_mul (hdelta z) ?_ (norm_nonneg _) (by positivity)
    simpa [sub_eq_add_neg, add_comm] using hdelta (z - 1)
  -- `BddAbove` on `verticalClosedStrip (-1) 2`
  have hbdd :
      BddAbove ((norm ∘ num) '' Complex.HadamardThreeLines.verticalClosedStrip (-1) 2) := by
    let fc := Tate.centered (thetaStar std) a
    obtain ⟨_, _, hp⟩ := zp.pair
    have hpc := hp.centered a
    have hregL := zp.left.centered a
    have hregR := zp.right.centered a⁻¹
    have hint2 : Integrable (Tate.twist fc 1 (2 : ℂ)) (Idele.classSlice F) :=
      hpc.center_integrable 1 hregL hregR 2
    have hintm2 : Integrable (Tate.twist fc 1 (-2 : ℂ)) (Idele.classSlice F) :=
      hpc.center_integrable 1 hregL hregR (-2)
    refine ⟨∫ t, (‖Tate.twist fc 1 (2 : ℂ) t‖ + ‖Tate.twist fc 1 (-2 : ℂ) t‖)
      ∂(Idele.classSlice F), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz1, hz2⟩ := hz
    dsimp only [Function.comp_apply, num, Tate.zeta]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hint2.norm.add hintm2.norm) (Eventually.of_forall fun t => ?_)
    simp only [Tate.twist, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re]
    change ‖fc t‖ * (Idele.moduleCharacter t) ^ z.re ≤
      ‖fc t‖ * (Idele.moduleCharacter t) ^ (2 : ℝ) +
        ‖fc t‖ * (Idele.moduleCharacter t) ^ (-(2 : ℝ))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have ht_pos := Idele.moduleCharacter_pos t
    rcases le_total 1 (Idele.moduleCharacter t) with ht | ht
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_le ht (by simpa using hz2)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge ht_pos ht (by linarith [show -1 ≤ z.re from hz1]))
  let C_den : ℝ := (1 + Real.exp 3) * (1 + (Real.exp 3) ^ 2)
  have hC_den_ge4 : 4 ≤ C_den := by
    dsimp [C_den]
    have h1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith
  let M : ℝ := C_den * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
    zetaThreeHalvesConst ^ (Module.finrank ℚ F)
  have hdiscr_pos_r : (0 : ℝ) < ((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hzeta_pos : 0 < zetaThreeHalvesConst ^ (Module.finrank ℚ F) :=
    pow_pos zetaThreeHalvesConst_pos _
  have hM_pos : 0 < M := by
    dsimp [M]
    have : 0 < ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hdiscr_pos_r _
    nlinarith [mul_pos this hzeta_pos]
  have hdiscr_ge1 : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) := by
    have : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
    exact Real.one_le_rpow this (by norm_num)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(-1 : ℝ)}, ‖num z‖ ≤ M := by
    intro z hz
    change z.re = -1 at hz
    rw [hnum_eq z (by linarith) (by linarith), norm_mul]
    have hden_le : ‖Tate.denom (1 : Hecke F) a z‖ ≤ C_den := by
      refine (hden_bound z).trans ?_
      rw [hz]
      have hmc_nn : 0 ≤ Idele.moduleCharacter a := (Idele.moduleCharacter_pos a).le
      have hmc1 : Idele.moduleCharacter a ^ (-(-1 : ℝ)) = Idele.moduleCharacter a := by
        norm_num
      have hmc2 : (Idele.moduleCharacter a) ^ ((1 : ℝ) - (-1 : ℝ)) ≤ (Real.exp 3) ^ 2 := by
        rw [show (1 : ℝ) - (-1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [Real.exp_pos 3]
      rw [hmc1]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hZ_le := (norm_Z_standard_boundary_le (F := F)).2 z hz
    calc
      ‖Tate.denom 1 a z‖ * ‖Z std 1 z‖
        ≤ C_den * (((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul hden_le hZ_le (norm_nonneg _) (by linarith)
      _ = M := by dsimp [M]; ring
  have hright : ∀ z ∈ Complex.re ⁻¹' {(2 : ℝ)}, ‖num z‖ ≤ M := by
    intro z hz
    change z.re = 2 at hz
    rw [hnum_eq z (by linarith) (by linarith), norm_mul]
    have hden_le : ‖Tate.denom (1 : Hecke F) a z‖ ≤ C_den := by
      refine (hden_bound z).trans ?_
      rw [hz]
      have h1 : (Idele.moduleCharacter a) ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ha_gt1.le (by norm_num)
      have h2 : (Idele.moduleCharacter a) ^ ((1 : ℝ) - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ha_gt1.le (by norm_num)
      nlinarith [Real.rpow_nonneg (Idele.moduleCharacter_pos a).le (-(2 : ℝ)),
        Real.rpow_nonneg (Idele.moduleCharacter_pos a).le ((1 : ℝ) - 2)]
    have hZ_le := (norm_Z_standard_boundary_le (F := F)).1 z hz
    calc
      ‖Tate.denom 1 a z‖ * ‖Z std 1 z‖
        ≤ C_den * (1 * zetaThreeHalvesConst ^ (Module.finrank ℚ F)) := by
          rw [one_mul]
          exact mul_le_mul hden_le hZ_le (norm_nonneg _) (by linarith)
      _ ≤ C_den * (((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiscr_ge1 hzeta_pos.le) (by linarith)
      _ = M := by dsimp [M]; ring
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := num) (z := s) (a := M) (b := M) (l := -1) (u := 2)
    (by norm_num) ⟨hs_lo, hs_hi⟩ hnum_diff.diffContOnCl hbdd hleft hright
  have hinterp : M ^ (1 - (s.re - -1) / (2 - -1)) * M ^ ((s.re - -1) / (2 - -1)) = M := by
    rw [← Real.rpow_add hM_pos]
    ring_nf
    exact Real.rpow_one M
  exact hhad.trans_eq hinterp

/-- Universal bound on `(s - 1) / ((1 - exp (- s / 4)) * (1 - exp (- (s - 1) / 4)))` over the
compact rectangle `[1 / 2, 3 / 2] × [-π, π]`. -/
private lemma exists_quarter_denom_ratio_bound :
    ∃ C_q : ℝ, 1 ≤ C_q ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 → |s.im| ≤ π → s ≠ 1 →
        ‖(s - 1) /
          ((1 - Complex.exp (-(1 / 4 : ℂ) * s)) *
            (1 - Complex.exp (-(1 / 4 : ℂ) * (s - 1))))‖ ≤ C_q := by
  let φ : ℂ → ℂ := fun z => 1 - Complex.exp (-(1 / 4 : ℂ) * (z - 1))
  have hφ_diff : Differentiable ℂ φ := by unfold φ; fun_prop
  have hdslope_diff : DifferentiableOn ℂ (dslope φ 1) Set.univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr hφ_diff.differentiableOn
  have hdslope_cont : Continuous (dslope φ 1) :=
    continuousOn_univ.mp hdslope_diff.continuousOn
  let ψ : ℂ → ℂ := fun z => (1 - Complex.exp (-(1 / 4 : ℂ) * z)) * dslope φ 1 z
  have hψ_cont : Continuous ψ :=
    (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hdslope_cont
  let K_box : Set ℂ := Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-π) π
  have hK_compact : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
  -- Show `ψ z ≠ 0` for all `z ∈ K_box`
  have hψ_ne : ∀ z ∈ K_box, ψ z ≠ 0 := by
    intro z hz
    obtain ⟨⟨hz_lo, hz_hi⟩, ⟨him_lo, him_hi⟩⟩ := Complex.mem_reProdIm.mp hz
    have hfirst_ne : (1 : ℂ) - Complex.exp (-(1 / 4 : ℂ) * z) ≠ 0 := by
      intro h0
      have heq : Complex.exp (-(1 / 4 : ℂ) * z) = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖Complex.exp (-(1 / 4 : ℂ) * z)‖ = 1 := by rw [heq, norm_one]
      rw [Complex.norm_exp] at hnorm
      have hre : (-(1 / 4 : ℂ) * z).re < 0 := by simp; linarith
      linarith [Real.exp_lt_one_iff.mpr hre]
    have hsecond_ne : dslope φ 1 z ≠ 0 := by
      by_cases hz1 : z = 1
      · subst hz1
        rw [dslope_same]
        have hd : HasDerivAt φ (1 / 4 : ℂ) 1 := by
          unfold φ
          have hlin : HasDerivAt (fun w : ℂ => -(1 / 4 : ℂ) * (w - 1)) (-(1 / 4 : ℂ)) 1 := by
            simpa using (((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (-(1 / 4 : ℂ)))
          have hexp := hlin.cexp
          have hsub := hexp.const_sub (1 : ℂ)
          simpa using hsub
        rw [hd.deriv]
        norm_num
      · intro h0
        have hsub := sub_smul_dslope φ 1 z
        rw [h0, smul_zero] at hsub
        have hφ1 : φ 1 = 0 := by simp [φ]
        have hφz : φ z = 0 := by linear_combination -hsub + hφ1
        have hexp1 : Complex.exp (-(1 / 4 : ℂ) * (z - 1)) = 1 :=
          (sub_eq_zero.mp hφz).symm
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have him_eq := congrArg Complex.im hk
        have him_lhs : (-(1 / 4 : ℂ) * (z - 1)).im = -z.im / 4 := by
          simp
          ring
        have him_rhs : ((k : ℂ) * (2 * (π : ℂ) * Complex.I)).im = (k : ℝ) * (2 * π) := by
          have : (k : ℂ) * (2 * (π : ℂ) * Complex.I) =
              (((k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [him_lhs, him_rhs] at him_eq
        have hk_zero : k = 0 := by
          by_contra hkne
          have habs_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            exact_mod_cast this
          have habs_eq : |(k : ℝ)| * (2 * π) = |-z.im / 4| := by
            have hcongr := congrArg abs him_eq.symm
            rwa [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hcongr
          have habs_im : |-z.im / 4| ≤ π / 4 := by
            rw [abs_div, abs_neg, show |(4 : ℝ)| = 4 by norm_num]
            have : |z.im| ≤ π := abs_le.mpr ⟨him_lo, him_hi⟩
            linarith
          nlinarith [Real.pi_pos]
        rw [hk_zero, Int.cast_zero, zero_mul] at hk
        apply hz1
        have : z - 1 = 0 := by linear_combination -(4 : ℂ) * hk
        exact sub_eq_zero.mp this
    exact mul_ne_zero hfirst_ne hsecond_ne
  have hinv_cont : ContinuousOn (fun z => (ψ z)⁻¹) K_box :=
    hψ_cont.continuousOn.inv₀ hψ_ne
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hinv_cont
  refine ⟨max 1 M₀, le_max_left _ _, ?_⟩
  intro s hs_lo hs_hi hsim hs1
  have hmem : s ∈ K_box :=
    Complex.mem_reProdIm.mpr ⟨⟨hs_lo, hs_hi⟩, abs_le.mp hsim⟩
  have heq : (s - 1) /
      ((1 - Complex.exp (-(1 / 4 : ℂ) * s)) *
        (1 - Complex.exp (-(1 / 4 : ℂ) * (s - 1)))) = (ψ s)⁻¹ := by
    dsimp [ψ]
    rw [dslope_of_ne φ hs1, slope_def_field]
    have hφ1 : φ 1 = 0 := by simp [φ]
    rw [hφ1, sub_zero]
    dsimp [φ]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]
  rw [heq]
  exact (hM₀ s hmem).trans (le_max_right _ _)

/-- Strip bound on `(s - 1) * Z (1 : Hecke F).standard 1 s` for `1 / 2 ≤ s.re ≤ 3 / 2`, `s ≠ 1`. -/
private lemma exists_sub_one_mul_Z_standard_strip_bound :
    ∃ C_Z : ℝ, 1 ≤ C_Z ∧
      ∀ (F : Type*) [Field F] [NumberField F] (s : ℂ),
        1 / 2 ≤ s.re → s.re ≤ 3 / 2 → s ≠ 1 →
          ‖(s - 1) * Z (1 : Hecke F).standard (1 : Hecke F) s‖ ≤
            C_Z * (|s.im| + 2) *
              ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
              zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by
  obtain ⟨C_q, hC_q_ge1, hC_q⟩ := exists_quarter_denom_ratio_bound
  let C_den : ℝ := (1 + Real.exp 3) * (1 + (Real.exp 3) ^ 2)
  let C_Z : ℝ := C_q * C_den
  have hC_den_ge1 : 1 ≤ C_den := by
    dsimp [C_den]
    have : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith
  refine ⟨C_Z, by dsimp [C_Z]; nlinarith, ?_⟩
  intro F _ _ s hs_lo hs_hi hs1
  let std := (1 : Hecke F).standard
  let zp := (1 : Hecke F).test_standard.zetaPair
  -- Helper expressing `Z std 1 s = num_a s / Tate.denom 1 a s` whenever `denom ≠ 0`
  have hZ_eq_div : ∀ (a : Idele F), Idele.moduleCharacter a ≠ 1 →
      Tate.denom (1 : Hecke F) a s ≠ 0 →
      Z std (1 : Hecke F) s =
        Tate.zeta (Tate.centered (thetaStar std) a) (1 : Hecke F) s /
          Tate.denom (1 : Hecke F) a s := by
    intro a ha_ne1 hden_ne
    have hs_ne : (1 : Hecke F) = 1 → s ≠ 0 ∧ s ≠ 1 := fun _ =>
      ⟨fun h => by rw [h] at hs_lo; norm_num at hs_lo, hs1⟩
    have hZ_an : AnalyticAt ℂ (Z std 1) s := (1 : Hecke F).test_standard.Z_analytic 1 s hs_ne
    have hraw_an : AnalyticAt ℂ (Tate.raw (thetaStar std) 1 a) s :=
      (zp.center_analytic 1 a s).div (Tate.denom_analytic 1 a s) hden_ne
    exact mero_eval hZ_an.meromorphicNFAt hraw_an.meromorphicNFAt
      (zp.completed_eq_raw 1 ha_ne1 s)
  -- Helper rewriting `(1 : Hecke F).zetaTwist w a⁻¹ = Complex.exp (-(x : ℂ) * w)`
  have htwist_exp : ∀ (x : ℝ) (a : Idele F),
      Idele.moduleCharacter a = Real.exp x → (1 : Hecke F) a = 1 →
      ∀ w : ℂ, (1 : Hecke F).zetaTwist w a⁻¹ = Complex.exp (-(x : ℂ) * w) := by
    intro x a hmc _ w
    rw [Hecke.zetaTwist_apply, Hecke.one_apply]
    change (1 : ℂ) * (Idele.moduleCharacter a⁻¹ : ℂ) ^ w = _
    rw [one_mul, map_inv, hmc, ← Real.exp_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-x)).ne'),
      ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp]
    push_cast
    ring
  by_cases him : |s.im| ≤ π
  · -- Small height `|s.im| ≤ π`: choose `x = 1 / 4`
    obtain ⟨a, hmc, hone⟩ := Tate.exists_exp (1 : Hecke F) (1 / 4)
    have ha_gt1 : 1 < Idele.moduleCharacter a := by
      rw [hmc, Real.one_lt_exp_iff]; norm_num
    have ha_le : Idele.moduleCharacter a ≤ Real.exp 3 := by
      rw [hmc, Real.exp_le_exp]; norm_num
    have hden_eq : Tate.denom (1 : Hecke F) a s =
        (1 - Complex.exp (-(1 / 4 : ℂ) * s)) *
          (1 - Complex.exp (-(1 / 4 : ℂ) * (s - 1))) := by
      rw [Tate.denom, Tate.delta, Tate.delta, htwist_exp (1 / 4) a hmc hone s,
        htwist_exp (1 / 4) a hmc hone (s - 1)]
      push_cast
      ring
    have hratio_le := hC_q s hs_lo hs_hi him hs1
    have hden_ne : Tate.denom (1 : Hecke F) a s ≠ 0 := by
      rw [hden_eq]
      intro h0
      rw [h0, div_zero, norm_zero] at hratio_le
      -- Wait: if denom = 0, div_zero gives 0 ≤ C_q (no contradiction), so check `denom ≠ 0` directly!
      have h1 : (1 : ℂ) - Complex.exp (-(1 / 4 : ℂ) * s) ≠ 0 := by
        intro he
        have hnorm : ‖Complex.exp (-(1 / 4 : ℂ) * s)‖ = 1 := by
          rw [(sub_eq_zero.mp he).symm, norm_one]
        rw [Complex.norm_exp] at hnorm
        have hre : (-(1 / 4 : ℂ) * s).re < 0 := by simp; linarith
        linarith [Real.exp_lt_one_iff.mpr hre]
      have h2 : (1 : ℂ) - Complex.exp (-(1 / 4 : ℂ) * (s - 1)) ≠ 0 := by
        intro he
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he).symm
        have him_eq := congrArg Complex.im hk
        have hL : (-(1 / 4 : ℂ) * (s - 1)).im = -s.im / 4 := by simp; ring
        have hR : ((k : ℂ) * (2 * (π : ℂ) * Complex.I)).im = (k : ℝ) * (2 * π) := by
          have : (k : ℂ) * (2 * (π : ℂ) * Complex.I) =
              (((k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [hL, hR] at him_eq
        have hk0 : k = 0 := by
          by_contra hkne
          have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            exact_mod_cast this
          have habs1 : |(k : ℝ)| * (2 * π) = |-s.im / 4| := by
            have hcongr := congrArg abs him_eq.symm
            rwa [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hcongr
          have habs2 : |-s.im / 4| ≤ π / 4 := by
            rw [abs_div, abs_neg, show |(4 : ℝ)| = 4 by norm_num]
            linarith
          nlinarith [Real.pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hk
        apply hs1
        have : s - 1 = 0 := by linear_combination -(4 : ℂ) * hk
        exact sub_eq_zero.mp this
      exact mul_ne_zero h1 h2 h0
    have hmul_div :
        (s - 1) * (Tate.zeta (Tate.centered (thetaStar std) a) 1 s / Tate.denom 1 a s) =
          ((s - 1) / Tate.denom 1 a s) *
            Tate.zeta (Tate.centered (thetaStar std) a) 1 s := by
      ring
    rw [hZ_eq_div a ha_gt1.ne' hden_ne, hmul_div, hden_eq, norm_mul]
    have hnum_le := norm_centered_zeta_le_of_strip ha_gt1 ha_le
      (by linarith : (-1 : ℝ) ≤ s.re) (by linarith : s.re ≤ 2)
    have h1_le_im2 : (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    have hzeta_nn : 0 ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) :=
      pow_nonneg zetaThreeHalvesConst_pos.le _
    have hdiscr_nn : 0 ≤ ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hC_Z_nn : 0 ≤ C_Z := by dsimp [C_Z]; positivity
    calc
      ‖(s - 1) /
          ((1 - Complex.exp (-(1 / 4 : ℂ) * s)) *
            (1 - Complex.exp (-(1 / 4 : ℂ) * (s - 1))))‖ *
        ‖Tate.zeta (Tate.centered (thetaStar std) a) 1 s‖
        ≤ C_q * (C_den * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul hratio_le hnum_le (norm_nonneg _) (by positivity)
      _ = (C_Z * 1) * (((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) := by dsimp [C_Z]; ring
      _ ≤ (C_Z * (|s.im| + 2)) * (((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_im2 hC_Z_nn)
            (mul_nonneg hdiscr_nn hzeta_nn)
      _ = C_Z * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by ring
  · -- Large height `|s.im| > π`: choose `x ∈ [1, 3]` with `x * |s.im| = (2 * n + 1) * π`
    push Not at him
    let y : ℝ := s.im
    have hy_pos : 0 < |y| := Real.pi_pos.trans him
    let m : ℕ := ⌊|y| / (2 * π)⌋₊
    have hm_le : 2 * π * (m : ℝ) ≤ |y| := by
      have := Nat.floor_le (div_nonneg (abs_nonneg y) (by positivity : 0 ≤ 2 * π))
      exact (le_div_iff₀' (by positivity : 0 < 2 * π)).mp this
    have hm_gt : |y| < 2 * π * ((m : ℝ) + 1) := by
      have := Nat.lt_floor_add_one (|y| / (2 * π))
      exact (div_lt_iff₀' (by positivity : 0 < 2 * π)).mp this
    let n : ℕ := if |y| ≤ (2 * (m : ℝ) + 1) * π then m else m + 1
    let x : ℝ := (2 * (n : ℝ) + 1) * π / |y|
    have hx_bounds : 1 ≤ x ∧ x ≤ 3 := by
      dsimp [x, n]
      split_ifs with hmid
      · constructor
        · rw [le_div_iff₀ hy_pos]; linarith
        · rw [div_le_iff₀ hy_pos]
          rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
          · rw [hm0] at hmid ⊢
            simp at hmid ⊢
            linarith
          · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            nlinarith [Real.pi_pos]
      · push Not at hmid
        push_cast
        constructor
        · rw [le_div_iff₀ hy_pos]; linarith [Real.pi_pos]
        · rw [div_le_iff₀ hy_pos]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith [Real.pi_pos]
    have hx_mul : x * |y| = (2 * (n : ℝ) + 1) * π := div_mul_cancel₀ _ hy_pos.ne'
    obtain ⟨a, hmc, hone⟩ := Tate.exists_exp (1 : Hecke F) x
    have ha_gt1 : 1 < Idele.moduleCharacter a := by
      rw [hmc, Real.one_lt_exp_iff]; linarith [hx_bounds.1]
    have ha_le : Idele.moduleCharacter a ≤ Real.exp 3 := by
      rw [hmc, Real.exp_le_exp]; exact hx_bounds.2
    -- Show `1 ≤ ‖1 - exp (-(x : ℂ) * w)‖` whenever `w.im = y`
    have hdelta_ge1 : ∀ w : ℂ, w.im = y → 1 ≤ ‖(1 : ℂ) - Complex.exp (-(x : ℂ) * w)‖ := by
      intro w hw_im
      let z : ℂ := -(x : ℂ) * w
      have hz_decomp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      have hzim : z.im = -x * y := by
        dsimp [z]
        simp [hw_im]
      have hexp_im : Complex.exp ((z.im : ℂ) * Complex.I) = -1 := by
        have hodd : Complex.exp (((2 * (n : ℂ) + 1) * (π : ℂ)) * Complex.I) = -1 := by
          have hsplit : ((2 * (n : ℂ) + 1) * (π : ℂ)) * Complex.I =
              (n : ℂ) * (2 * (π : ℂ) * Complex.I) + (π : ℂ) * Complex.I := by ring
          rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
            one_pow, one_mul, Complex.exp_pi_mul_I]
        rcases le_or_gt 0 y with hy_nn | hy_neg
        · have hy_abs : |y| = y := abs_of_nonneg hy_nn
          have heq : (z.im : ℂ) * Complex.I = -(((2 * (n : ℂ) + 1) * (π : ℂ)) * Complex.I) := by
            rw [hzim, ← hy_abs]
            have : (-x * |y| : ℝ) = -((2 * (n : ℝ) + 1) * π) := by linarith [hx_mul]
            rw [this]
            push_cast
            ring
          rw [heq, Complex.exp_neg, hodd, inv_neg, inv_one]
        · have hy_abs : |y| = -y := abs_of_neg hy_neg
          have heq : (z.im : ℂ) * Complex.I = ((2 * (n : ℂ) + 1) * (π : ℂ)) * Complex.I := by
            have : -x * y = x * |y| := by rw [hy_abs]; ring
            rw [hzim, this, hx_mul]
            push_cast
            ring
          rw [heq, hodd]
      have hexp_z : Complex.exp z = -(Real.exp z.re : ℂ) := by
        conv_lhs => rw [hz_decomp]
        rw [Complex.exp_add, hexp_im, Complex.ofReal_exp, mul_neg, mul_one]
      change 1 ≤ ‖(1 : ℂ) - Complex.exp z‖
      rw [hexp_z, sub_neg_eq_add, show (1 : ℂ) + (Real.exp z.re : ℂ) =
        ((1 + Real.exp z.re : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos z.re]
    have hden_eq : Tate.denom (1 : Hecke F) a s =
        (1 - Complex.exp (-(x : ℂ) * s)) *
          (1 - Complex.exp (-(x : ℂ) * (s - 1))) := by
      rw [Tate.denom, Tate.delta, Tate.delta, htwist_exp x a hmc hone s,
        htwist_exp x a hmc hone (s - 1)]
    have hden_ge1 : 1 ≤ ‖Tate.denom (1 : Hecke F) a s‖ := by
      rw [hden_eq, norm_mul]
      have h1 := hdelta_ge1 s rfl
      have h2 := hdelta_ge1 (s - 1) (by simp [y])
      nlinarith
    have hden_ne : Tate.denom (1 : Hecke F) a s ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans_le hden_ge1)
    rw [hZ_eq_div a ha_gt1.ne' hden_ne, mul_div_assoc', norm_div, norm_mul]
    have hnum_le := norm_centered_zeta_le_of_strip ha_gt1 ha_le
      (by linarith : (-1 : ℝ) ≤ s.re) (by linarith : s.re ≤ 2)
    have hs_sub1_le : ‖s - 1‖ ≤ |s.im| + 2 := by
      calc
        ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
        _ ≤ 1 + |s.im| := by
            have hre_abs : |(s - 1).re| ≤ 1 := by
              rw [Complex.sub_re, Complex.one_re, abs_le]
              constructor <;> linarith
            have him_abs : |(s - 1).im| = |s.im| := by simp
            linarith
        _ ≤ |s.im| + 2 := by linarith
    have hzeta_nn : 0 ≤ zetaThreeHalvesConst ^ (Module.finrank ℚ F) :=
      pow_nonneg zetaThreeHalvesConst_pos.le _
    have hdiscr_nn : 0 ≤ ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htail_nn : 0 ≤ C_den * (|s.im| + 2) *
        ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
        zetaThreeHalvesConst ^ (Module.finrank ℚ F) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hdiscr_nn) hzeta_nn
    calc
      ‖s - 1‖ * ‖Tate.zeta (Tate.centered (thetaStar std) a) 1 s‖ / ‖Tate.denom 1 a s‖
        ≤ ‖s - 1‖ * ‖Tate.zeta (Tate.centered (thetaStar std) a) 1 s‖ / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge1
      _ = ‖s - 1‖ * ‖Tate.zeta (Tate.centered (thetaStar std) a) 1 s‖ := div_one _
      _ ≤ (|s.im| + 2) * (C_den * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul hs_sub1_le hnum_le (norm_nonneg _) (by positivity)
      _ = 1 * (C_den * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) := by ring
      _ ≤ C_q * (C_den * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F)) :=
          mul_le_mul_of_nonneg_right hC_q_ge1 htail_nn
      _ = C_Z * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F) := by dsimp [C_Z]; ring

/-- Uniform archimedean bound `‖(1 : Hecke F).invArch s‖ ≤ exp (C_arch * [F : ℚ] * (|s.im| + 1))`
for `1 / 2 ≤ s.re ≤ 3 / 2`. -/
private lemma exists_invArch_one_strip_bound :
    ∃ C_arch : ℝ, 1 ≤ C_arch ∧
      ∀ (F : Type*) [Field F] [NumberField F] (s : ℂ),
        1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
          ‖(1 : Hecke F).invArch s‖ ≤
            Real.exp (C_arch * (Module.finrank ℚ F : ℝ) * (|s.im| + 1)) := by
  -- 1. Bound `Real.Gamma` on `[1 / 4, 3 / 2]` by compactness
  have hGamma_cont : ContinuousOn Real.Gamma (Set.Icc (1 / 4 : ℝ) (3 / 2)) := by
    intro x hx
    refine (Real.differentiableAt_Gamma fun n => ?_).continuousAt.continuousWithinAt
    have : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    linarith [hx.1]
  obtain ⟨M_Γ, hM_Γ⟩ := isCompact_Icc.exists_bound_of_continuousOn hGamma_cont
  -- 2. Bound `(Gammaℝ s)⁻¹` and `(π * Gammaℂ s)⁻¹` on the compact box `[1/2, 3/2] × [-1, 1]`
  let K_arch : Set ℂ := Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact K_arch := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M_R, hM_R⟩ := hK_compact.exists_bound_of_continuousOn
    Complex.differentiable_Gammaℝ_inv.continuous.continuousOn
  have hC_diff : Differentiable ℂ (fun s : ℂ => ((π : ℂ) * Complex.Gammaℂ s)⁻¹) := by
    simp_rw [mul_inv]
    exact (differentiable_const _).mul Complex.differentiable_Gammaℂ_inv
  obtain ⟨M_C, hM_C⟩ := hK_compact.exists_bound_of_continuousOn hC_diff.continuous.continuousOn
  -- Helper: `‖Complex.cos w‖ ≤ Real.exp ‖w‖`
  have hnorm_cos : ∀ w : ℂ, ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
    intro w
    rw [Complex.cos]
    have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      calc
        (w * Complex.I).re ≤ ‖w * Complex.I‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
    have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      calc
        (-w * Complex.I).re ≤ ‖-w * Complex.I‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc
      ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
        = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by linarith
      _ = Real.exp ‖w‖ := by ring
  let B₀ : ℝ := max 1 (max M_R (max M_C ((max 1 M_Γ) ^ 2 * (2 * π + 1) ^ 2)))
  let C_arch : ℝ := Real.log B₀ + 2 * π + 4
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hC_arch_ge1 : 1 ≤ C_arch := by
    dsimp [C_arch]
    have : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀_ge1
    linarith [Real.two_le_pi]
  refine ⟨C_arch, hC_arch_ge1, ?_⟩
  intro F _ _ s hs_lo hs_hi
  -- Bound each local archimedean factor `((1 : Hecke F).gammaFactor w s)⁻¹` by `exp (C_arch * (|s.im| + 1))`
  have hloc : ∀ w : InfinitePlace F,
      ‖((1 : Hecke F).gammaFactor w s)⁻¹‖ ≤ Real.exp (C_arch * (|s.im| + 1)) := by
    intro w
    have hexp_ge_B₀ : B₀ ≤ Real.exp (C_arch * (|s.im| + 1)) := by
      calc
        B₀ = Real.exp (Real.log B₀) := (Real.exp_log (zero_lt_one.trans_le hB₀_ge1)).symm
        _ ≤ Real.exp (C_arch * 1) := by
            rw [Real.exp_le_exp]
            dsimp [C_arch]
            linarith [Real.pi_pos]
        _ ≤ Real.exp (C_arch * (|s.im| + 1)) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s.im]) (by linarith)
    by_cases him : |s.im| ≤ 1
    · have hmem : s ∈ K_arch :=
        Complex.mem_reProdIm.mpr ⟨⟨hs_lo, hs_hi⟩, abs_le.mp him⟩
      rw [Hecke.gammaFactor]
      split
      · rw [Hecke.parityBit_one, Nat.cast_zero, add_zero]
        refine (hM_R s hmem).trans (le_trans ?_ hexp_ge_B₀)
        exact (le_max_left _ _).trans (le_max_right _ _)
      · refine (hM_C s hmem).trans (le_trans ?_ hexp_ge_B₀)
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · push Not at him
      have hGammaℝ_bound : ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 5 / 2 →
          ‖Complex.Gammaℝ u‖ ≤ max 1 M_Γ := by
        intro u hu_lo hu_hi
        rw [Complex.Gammaℝ_def, norm_mul]
        have hpi_le1 : ‖(π : ℂ) ^ (-u / 2)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
          have hre : (-u / 2).re ≤ 0 := by simp; linarith
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) hre
        have hgam_le : ‖Complex.Gamma (u / 2)‖ ≤ max 1 M_Γ := by
          have hre_pos : 0 < (u / 2).re := by simp; linarith
          refine (norm_complex_gamma_le_real_gamma hre_pos).trans ?_
          have hmem_Icc : (u / 2).re ∈ Set.Icc (1 / 4 : ℝ) (3 / 2) := by
            simp; constructor <;> linarith
          exact (le_abs_self _).trans ((hM_Γ _ hmem_Icc).trans (le_max_right _ _))
        exact (mul_le_mul hpi_le1 hgam_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      -- Reflection identity `(Gammaℝ s)⁻¹ = Gammaℝ (2 - s) * cos (π * (s - 1) / 2)`
      have hrefl_s : (Complex.Gammaℝ s)⁻¹ =
          Complex.Gammaℝ (2 - s) * Complex.cos ((π : ℂ) * (s - 1) / 2) := by
        have hprod := Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add (s - 1)
        have h1 : (1 : ℂ) - (s - 1) = 2 - s := by ring
        have h2 : (1 : ℂ) + (s - 1) = s := by ring
        rw [h1, h2] at hprod
        have hs_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
        have hcos_ne : Complex.cos ((π : ℂ) * (s - 1) / 2) ≠ 0 := by
          intro h0
          rw [h0, inv_zero] at hprod
          exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)) hs_ne hprod
        apply mul_left_cancel₀ hs_ne
        rw [mul_inv_cancel₀ hs_ne]
        calc
          1 = (Complex.Gammaℝ (2 - s) * Complex.Gammaℝ s) *
                Complex.cos ((π : ℂ) * (s - 1) / 2) := by
                rw [hprod, inv_mul_cancel₀ hcos_ne]
          _ = Complex.Gammaℝ s *
                (Complex.Gammaℝ (2 - s) * Complex.cos ((π : ℂ) * (s - 1) / 2)) := by ring
      have hnorm_s :
          ‖(Complex.Gammaℝ s)⁻¹‖ ≤
            (max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π) := by
        rw [hrefl_s, norm_mul]
        have h1 := hGammaℝ_bound (2 - s) (by simp; linarith) (by simp; linarith)
        have h2 : ‖Complex.cos ((π : ℂ) * (s - 1) / 2)‖ ≤ Real.exp (π * |s.im| / 2 + π) := by
          refine (hnorm_cos _).trans ?_
          rw [Real.exp_le_exp]
          have hnorm_arg : ‖(π : ℂ) * (s - 1) / 2‖ = (π / 2) * ‖s - 1‖ := by
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
              Complex.norm_ofNat]
            ring
          rw [hnorm_arg]
          have hs1_le : ‖s - 1‖ ≤ 1 + |s.im| := by
            refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
            have : |(s - 1).re| ≤ 1 := by
              rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
            simpa using add_le_add_right this |s.im|
          nlinarith [Real.pi_pos]
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_left 1 M_Γ |> zero_le_one.trans)
      rw [Hecke.gammaFactor]
      split
      · rw [Hecke.parityBit_one, Nat.cast_zero, add_zero]
        refine hnorm_s.trans ?_
        have hM_le_B₀ : max 1 M_Γ ≤ B₀ := by
          have hge1 : 1 ≤ max 1 M_Γ := le_max_left _ _
          have : max 1 M_Γ ≤ (max 1 M_Γ) ^ 2 * (2 * π + 1) ^ 2 := by
            have h2pi : 1 ≤ (2 * π + 1) ^ 2 := by nlinarith [Real.two_le_pi]
            nlinarith
          exact this.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        calc
          (max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π)
            ≤ B₀ * Real.exp (π * |s.im| / 2 + π) := by gcongr
          _ = Real.exp (Real.log B₀ + (π * |s.im| / 2 + π)) := by
              rw [Real.exp_add (Real.log B₀), Real.exp_log (zero_lt_one.trans_le hB₀_ge1)]
          _ ≤ Real.exp (C_arch * (|s.im| + 1)) := by
              rw [Real.exp_le_exp]
              dsimp [C_arch]
              have hnn : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀_ge1
              nlinarith [Real.pi_pos, abs_nonneg s.im]
      · -- Complex place: `((π * Gammaℂ s)⁻¹) = π⁻¹ * (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹`
        rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv, norm_mul, norm_mul]
        -- Reflection for `(Gammaℝ (s + 1))⁻¹` via `Gammaℝ (3 - s)`
        have h1_sub_ne : (1 : ℂ) - s ≠ 0 := by
          intro h0
          have := congrArg Complex.im h0
          simp at this
          linarith [show 1 < |s.im| from him, show |s.im| = 0 by simp [this]]
        have hrefl_s1 : (Complex.Gammaℝ (s + 1))⁻¹ =
            ((2 * (π : ℂ)) / (1 - s)) * Complex.Gammaℝ (3 - s) *
              Complex.cos ((π : ℂ) * s / 2) := by
          have hprod := Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add s
          have hshift := Complex.Gammaℝ_add_two h1_sub_ne
          have h3s : (1 : ℂ) - s + 2 = 3 - s := by ring
          have h1s : (1 : ℂ) + s = s + 1 := add_comm _ _
          rw [h3s] at hshift
          rw [h1s] at hprod
          have hs1_ne : Complex.Gammaℝ (s + 1) ≠ 0 :=
            Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          have hcos_ne : Complex.cos ((π : ℂ) * s / 2) ≠ 0 := by
            intro h0
            rw [h0, inv_zero] at hprod
            have h3s_ne : Complex.Gammaℝ (3 - s) ≠ 0 :=
              Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
            have h1ms_ne : Complex.Gammaℝ (1 - s) ≠ 0 := by
              intro h10
              rw [h10, zero_mul, zero_div, zero_div] at hshift
              exact h3s_ne hshift
            exact mul_ne_zero h1ms_ne hs1_ne hprod
          have h1ms_eq : Complex.Gammaℝ (1 - s) =
              ((2 * (π : ℂ)) / (1 - s)) * Complex.Gammaℝ (3 - s) := by
            rw [hshift]
            have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [h1_sub_ne, hpi_ne]
          apply mul_left_cancel₀ hs1_ne
          rw [mul_inv_cancel₀ hs1_ne]
          calc
            1 = (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (s + 1)) *
                  Complex.cos ((π : ℂ) * s / 2) := by
                  rw [hprod, inv_mul_cancel₀ hcos_ne]
            _ = Complex.Gammaℝ (s + 1) *
                  (((2 * (π : ℂ)) / (1 - s)) * Complex.Gammaℝ (3 - s) *
                    Complex.cos ((π : ℂ) * s / 2)) := by
                  rw [h1ms_eq]; ring
        have hnorm_s1 :
            ‖(Complex.Gammaℝ (s + 1))⁻¹‖ ≤
              (2 * π + 1) * (max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π) := by
          rw [hrefl_s1, norm_mul, norm_mul]
          have h1ms_ge1 : 1 ≤ ‖(1 : ℂ) - s‖ := by
            calc
              1 ≤ |s.im| := him.le
              _ = |(1 - s).im| := by simp
              _ ≤ ‖(1 : ℂ) - s‖ := Complex.abs_im_le_norm _
          have hrat : ‖(2 * (π : ℂ)) / (1 - s)‖ ≤ 2 * π + 1 := by
            rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le]
            calc
              2 * π / ‖(1 : ℂ) - s‖ ≤ 2 * π / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one h1ms_ge1
              _ ≤ 2 * π + 1 := by linarith
          have hgam3 := hGammaℝ_bound (3 - s) (by simp; linarith) (by simp; linarith)
          have hcos2 : ‖Complex.cos ((π : ℂ) * s / 2)‖ ≤ Real.exp (π * |s.im| / 2 + π) := by
            refine (hnorm_cos _).trans ?_
            rw [Real.exp_le_exp]
            have hnorm_arg : ‖(π : ℂ) * s / 2‖ = (π / 2) * ‖s‖ := by
              rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                Complex.norm_ofNat]
              ring
            rw [hnorm_arg]
            have hs_le : ‖s‖ ≤ 2 + |s.im| := by
              refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
              have : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith
            nlinarith [Real.pi_pos]
          exact mul_le_mul
            (mul_le_mul hrat hgam3 (norm_nonneg _) (by positivity))
            hcos2 (norm_nonneg _) (by positivity)
        have hpi_inv_le1 : ‖((π : ℂ))⁻¹‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
        have hprod_le_B₀ : (max 1 M_Γ) ^ 2 * (2 * π + 1) ≤ B₀ := by
          have : (max 1 M_Γ) ^ 2 * (2 * π + 1) ≤ (max 1 M_Γ) ^ 2 * (2 * π + 1) ^ 2 := by
            have h1 : 1 ≤ 2 * π + 1 := by linarith [Real.two_le_pi]
            calc
              (max 1 M_Γ) ^ 2 * (2 * π + 1)
                = (max 1 M_Γ) ^ 2 * ((2 * π + 1) * 1) := by ring
              _ ≤ (max 1 M_Γ) ^ 2 * ((2 * π + 1) * (2 * π + 1)) := by gcongr
              _ = (max 1 M_Γ) ^ 2 * (2 * π + 1) ^ 2 := by ring
          exact this.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        rw [← mul_assoc]
        calc
          ‖((π : ℂ))⁻¹‖ * ‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖
            ≤ 1 * ((max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π)) *
                ((2 * π + 1) * (max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π)) :=
              mul_le_mul
                (mul_le_mul hpi_inv_le1 hnorm_s (norm_nonneg _) zero_le_one)
                hnorm_s1 (norm_nonneg _) (by positivity)
          _ = ((max 1 M_Γ) ^ 2 * (2 * π + 1)) * Real.exp (π * |s.im| + 2 * π) := by
              have hexp_add :
                  Real.exp (π * |s.im| / 2 + π) * Real.exp (π * |s.im| / 2 + π) =
                    Real.exp (π * |s.im| + 2 * π) := by
                rw [← Real.exp_add]; congr 1; ring
              calc
                1 * ((max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π)) *
                    ((2 * π + 1) * (max 1 M_Γ) * Real.exp (π * |s.im| / 2 + π))
                  = ((max 1 M_Γ) ^ 2 * (2 * π + 1)) *
                      (Real.exp (π * |s.im| / 2 + π) * Real.exp (π * |s.im| / 2 + π)) := by ring
                _ = ((max 1 M_Γ) ^ 2 * (2 * π + 1)) * Real.exp (π * |s.im| + 2 * π) := by
                    rw [hexp_add]
          _ ≤ B₀ * Real.exp (π * |s.im| + 2 * π) := by gcongr
          _ = Real.exp (Real.log B₀ + (π * |s.im| + 2 * π)) := by
              rw [Real.exp_add (Real.log B₀), Real.exp_log (zero_lt_one.trans_le hB₀_ge1)]
          _ ≤ Real.exp (C_arch * (|s.im| + 1)) := by
              rw [Real.exp_le_exp]
              dsimp [C_arch]
              have hnn : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀_ge1
              nlinarith [Real.pi_pos, abs_nonneg s.im]
  -- Take product across `InfinitePlace F`
  rw [Hecke.invArch, norm_prod]
  have hcard_le : (Fintype.card (InfinitePlace F) : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
    have h2 := InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
    exact_mod_cast (show Fintype.card (InfinitePlace F) ≤ Module.finrank ℚ F by omega)
  calc
    (∏ w : InfinitePlace F, ‖((1 : Hecke F).gammaFactor w s)⁻¹‖)
      ≤ ∏ _w : InfinitePlace F, Real.exp (C_arch * (|s.im| + 1)) := by
        gcongr with w _
        exact hloc w
    _ = Real.exp ((Fintype.card (InfinitePlace F) : ℝ) * (C_arch * (|s.im| + 1))) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * (C_arch * (|s.im| + 1))) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.exp (C_arch * (Module.finrank ℚ F : ℝ) * (|s.im| + 1)) := by ring_nf

/-- Combined upper and lower strip growth bound on the entire pole-removed Dedekind zeta
continuation `g` across `1 / 2 ≤ s.re ≤ 4`. -/
private lemma exists_poleRemovedZeta_strip_growth_const :
    ∃ C₁ : ℝ, 2 ≤ C₁ ∧
      ∀ (F : Type) [Field F] [NumberField F] {g : ℂ → ℂ},
        IsContinuation F g →
          (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 4 →
            ‖g s‖ ≤
              Real.exp (C₁ * ((Module.finrank ℚ F : ℝ) * (|s.im| + 1) +
                Real.log ((NumberField.discr F).natAbs : ℝ)))) ∧
          (∀ y : ℝ,
            Real.exp (-C₁ * (Module.finrank ℚ F : ℝ)) ≤ ‖g (2 + (y : ℂ) * Complex.I)‖) := by
  obtain ⟨C_Z, hC_Z_ge1, hC_Z⟩ := exists_sub_one_mul_Z_standard_strip_bound
  obtain ⟨C_arch, hC_arch_ge1, hC_arch⟩ := exists_invArch_one_strip_bound
  let C₁ : ℝ := C_arch + Real.log C_Z + Real.log zetaThreeHalvesConst + 4
  have hC₁_ge2 : 2 ≤ C₁ := by
    dsimp [C₁]
    have h1 : 0 ≤ Real.log C_Z := Real.log_nonneg hC_Z_ge1
    have h2 : 0 ≤ Real.log zetaThreeHalvesConst := Real.log_nonneg one_le_zetaThreeHalvesConst
    linarith
  refine ⟨C₁, hC₁_ge2, ?_⟩
  intro F _ _ g hg
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hdiscr_ge1 : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hlog_discr_nn : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
    Real.log_nonneg hdiscr_ge1
  have hg_eq_L : ∀ s : ℂ, s ≠ 1 → g s = (s - 1) * (1 : Hecke F).L ∅ s := by
    intro s hs1
    have hmero := congrFun hg.meromorphicZeta_eq_L s
    rw [meromorphicZeta] at hmero
    rw [← hmero, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  -- Prove upper bound first for `s ≠ 1`, then extend to `s = 1` by continuity of `g`
  have hupper_ne1 : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 4 → s ≠ 1 →
      ‖g s‖ ≤
        Real.exp (C₁ * ((Module.finrank ℚ F : ℝ) * (|s.im| + 1) +
          Real.log ((NumberField.discr F).natAbs : ℝ))) := by
    intro s hs_lo hs_hi hs1
    by_cases hs32 : 3 / 2 ≤ s.re
    · -- Right half `3 / 2 ≤ s.re ≤ 4`: direct Euler product bound
      rw [hg_eq_L s hs1, norm_mul]
      have hL_le := (norm_L_one_and_inv_le_of_re_ge (F := F) hs32).1
      have hs1_le : ‖s - 1‖ ≤ Real.exp (|s.im| + 3) := by
        have h1 : ‖s - 1‖ ≤ 3 + |s.im| := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          have : |(s - 1).re| ≤ 3 := by
            rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
          simpa using add_le_add_right this |s.im|
        exact h1.trans (by linarith [Real.add_one_le_exp (|s.im| + 3)])
      have hpow_exp : zetaThreeHalvesConst ^ (Module.finrank ℚ F) =
          Real.exp ((Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) := by
        rw [Real.exp_nat_mul, Real.exp_log zetaThreeHalvesConst_pos]
      rw [hpow_exp] at hL_le
      calc
        ‖s - 1‖ * ‖(1 : Hecke F).L ∅ s‖
          ≤ Real.exp (|s.im| + 3) *
              Real.exp ((Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) :=
            mul_le_mul hs1_le hL_le (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp ((|s.im| + 3) +
              (Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (C₁ * ((Module.finrank ℚ F : ℝ) * (|s.im| + 1) +
              Real.log ((NumberField.discr F).natAbs : ℝ))) := by
            rw [Real.exp_le_exp]
            dsimp [C₁]
            have hlogZ_nn : 0 ≤ Real.log C_Z := Real.log_nonneg hC_Z_ge1
            have hlog3_nn : 0 ≤ Real.log zetaThreeHalvesConst :=
              Real.log_nonneg one_le_zetaThreeHalvesConst
            have him_deg : |s.im| ≤ (Module.finrank ℚ F : ℝ) * |s.im| := by
              simpa using mul_le_mul_of_nonneg_right hdeg_ge1 (abs_nonneg s.im)
            nlinarith [abs_nonneg s.im]
    · -- Strip `1 / 2 ≤ s.re < 3 / 2`, `s ≠ 1`: `g s = invArch s * ((s - 1) * Z std 1 s)`
      push Not at hs32
      have hinv_ne : (1 : Hecke F).invArch s ≠ 0 := (1 : Hecke F).invArch_ne (by linarith)
      have hgs : g s = (1 : Hecke F).invArch s *
          ((s - 1) * Z (1 : Hecke F).standard (1 : Hecke F) s) := by
        rw [hg_eq_L s hs1, (1 : Hecke F).L_eq_arch_mul_Z hinv_ne]
        ring
      rw [hgs, norm_mul]
      have harch_le := hC_arch F s hs_lo hs32.le
      have hZ_le := hC_Z F s hs_lo hs32.le hs1
      have hZ_exp :
          C_Z * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
            zetaThreeHalvesConst ^ (Module.finrank ℚ F) ≤
            Real.exp (Real.log C_Z + (|s.im| + 2) +
              (3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
              (Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) := by
        have h1 : C_Z = Real.exp (Real.log C_Z) :=
          (Real.exp_log (zero_lt_one.trans_le hC_Z_ge1)).symm
        have h2 : |s.im| + 2 ≤ Real.exp (|s.im| + 2) := by
          linarith [Real.add_one_le_exp (|s.im| + 2)]
        have h3 : ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) =
            Real.exp ((3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ)) := by
          rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hdiscr_ge1), mul_comm]
        have h4 : zetaThreeHalvesConst ^ (Module.finrank ℚ F) =
            Real.exp ((Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) := by
          rw [Real.exp_nat_mul, Real.exp_log zetaThreeHalvesConst_pos]
        have hpair1 : C_Z * (|s.im| + 2) ≤ Real.exp (Real.log C_Z) * Real.exp (|s.im| + 2) := by
          rw [← h1]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        calc
          C_Z * (|s.im| + 2) * ((NumberField.discr F).natAbs : ℝ) ^ (3 / 2 : ℝ) *
              zetaThreeHalvesConst ^ (Module.finrank ℚ F)
            ≤ Real.exp (Real.log C_Z) * Real.exp (|s.im| + 2) *
                Real.exp ((3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ)) *
                Real.exp ((Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) := by
              rw [h3, h4]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpair1 (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp (Real.log C_Z + (|s.im| + 2) +
                (3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
                (Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) := by
              simp only [Real.exp_add]
      calc
        ‖(1 : Hecke F).invArch s‖ * ‖(s - 1) * Z (1 : Hecke F).standard 1 s‖
          ≤ Real.exp (C_arch * (Module.finrank ℚ F : ℝ) * (|s.im| + 1)) *
              Real.exp (Real.log C_Z + (|s.im| + 2) +
                (3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
                (Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst) :=
            mul_le_mul harch_le (hZ_le.trans hZ_exp) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (C_arch * (Module.finrank ℚ F : ℝ) * (|s.im| + 1) +
              (Real.log C_Z + (|s.im| + 2) +
                (3 / 2 : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
                (Module.finrank ℚ F : ℝ) * Real.log zetaThreeHalvesConst)) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (C₁ * ((Module.finrank ℚ F : ℝ) * (|s.im| + 1) +
              Real.log ((NumberField.discr F).natAbs : ℝ))) := by
            rw [Real.exp_le_exp]
            dsimp [C₁]
            have hlogZ_nn : 0 ≤ Real.log C_Z := Real.log_nonneg hC_Z_ge1
            have hlog3_nn : 0 ≤ Real.log zetaThreeHalvesConst :=
              Real.log_nonneg one_le_zetaThreeHalvesConst
            have him_deg : |s.im| ≤ (Module.finrank ℚ F : ℝ) * |s.im| := by
              simpa using mul_le_mul_of_nonneg_right hdeg_ge1 (abs_nonneg s.im)
            nlinarith [abs_nonneg s.im]
  constructor
  · intro s hs_lo hs_hi
    by_cases hs1 : s = 1
    · subst hs1
      -- Take limit `1 + Complex.ofReal (((n : ℝ) + 1)⁻¹) → 1`
      let seq : ℕ → ℂ := fun n => (1 : ℂ) + Complex.ofReal (((n : ℝ) + 1)⁻¹)
      have htend : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          Tendsto.inv_tendsto_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hcomp := tendsto_const_nhds (x := (1 : ℂ)).add
          ((Complex.continuous_ofReal.tendsto 0).comp hreal)
        simpa [seq] using hcomp
      have hnorm_tend :
          Tendsto (fun n : ℕ => ‖g (seq n)‖) atTop (𝓝 ‖g 1‖) :=
        (continuous_norm.comp hg.entire.continuous).continuousAt.tendsto.comp htend
      refine le_of_tendsto hnorm_tend ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hre_eq : (seq n).re = 1 + ((n : ℝ) + 1)⁻¹ := rfl
      have him_eq : (seq n).im = 0 := by
        dsimp [seq]
        exact add_zero 0
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hne1 : seq n ≠ 1 := by
        intro he
        have := congrArg Complex.re he
        rw [hre_eq, Complex.one_re] at this
        linarith
      have hstep := hupper_ne1 (seq n)
        (by rw [hre_eq]; linarith) (by rw [hre_eq]; linarith) hne1
      simpa [him_eq] using hstep
    · exact hupper_ne1 s hs_lo hs_hi hs1
  · -- Lower bound on `‖g (2 + y * I)‖`
    intro y
    let z : ℂ := 2 + (y : ℂ) * Complex.I
    have hz_re : z.re = 2 := by simp [z]
    have hz_ne1 : z ≠ 1 := by intro h; have := congrArg Complex.re h; simp [z] at this
    rw [hg_eq_L z hz_ne1, norm_mul]
    have hz1_ge1 : 1 ≤ ‖z - 1‖ := by
      calc
        1 = |(z - 1).re| := by simp [z]; norm_num
        _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    have hL_inv_le := (norm_L_one_and_inv_le_of_re_ge (F := F) (s := z) (by linarith)).2
    rw [norm_inv] at hL_inv_le
    have hL_ne : 0 < ‖(1 : Hecke F).L ∅ z‖ :=
      norm_pos_iff.mpr ((1 : Hecke F).L_ne_zero ∅ (by linarith))
    have hL_ge : (zetaThreeHalvesConst ^ (Module.finrank ℚ F))⁻¹ ≤ ‖(1 : Hecke F).L ∅ z‖ :=
      (inv_le_comm₀ (pow_pos zetaThreeHalvesConst_pos _) hL_ne).mpr hL_inv_le
    have hexp_le :
        Real.exp (-C₁ * (Module.finrank ℚ F : ℝ)) ≤
          (zetaThreeHalvesConst ^ (Module.finrank ℚ F))⁻¹ := by
      have hrhs : (zetaThreeHalvesConst ^ (Module.finrank ℚ F))⁻¹ =
          Real.exp (-(Real.log zetaThreeHalvesConst * (Module.finrank ℚ F : ℝ))) := by
        rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log zetaThreeHalvesConst_pos]
      rw [hrhs, Real.exp_le_exp]
      dsimp [C₁]
      nlinarith [hC_arch_ge1, Real.log_nonneg hC_Z_ge1]
    calc
      Real.exp (-C₁ * (Module.finrank ℚ F : ℝ))
        ≤ 1 * (zetaThreeHalvesConst ^ (Module.finrank ℚ F))⁻¹ := by
          rw [one_mul]; exact hexp_le
      _ ≤ ‖z - 1‖ * ‖(1 : Hecke F).L ∅ z‖ :=
          mul_le_mul hz1_ge1 hL_ge (inv_nonneg.mpr (pow_nonneg zetaThreeHalvesConst_pos.le _))
            (norm_nonneg _)

/-! ## Section 3: Borel–Carathéodory Bound on `logDeriv g` Under `dedekindZeta_criticalLine` -/

/-- Under ERH (`dedekindZeta_criticalLine`), the entire pole-removed Dedekind zeta continuation `g`
has no zeros in the open right half-plane `{s : ℂ | 1 / 2 < s.re}`. -/
private lemma poleRemovedZeta_ne_zero_of_one_half_lt_re {F : Type} [Field F] [NumberField F]
    {g : ℂ → ℂ} (hg : IsContinuation F g)
    (hcrit : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    g s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; exact hg.one_ne_zero
  · rcases lt_or_ge s.re 1 with hlt1 | hge1
    · intro h0
      have hhalf := hcrit s (by linarith) hlt1 h0
      linarith
    · intro h0
      have hres := hecke_residue (1 : Hecke F) hge1
      rw [← hg.meromorphicZeta_eq_L, ite_eq_right (fun h => hs1 h.1)] at hres
      have hord_pos : 0 < meromorphicOrderAt (meromorphicZeta g) s :=
        hg.order_pos_iff.mpr h0
      have hne_top := hg.order_ne_top s
      cases hord : meromorphicOrderAt (meromorphicZeta g) s with
      | top => exact hne_top hord
      | coe m =>
        rw [hord] at hord_pos hres
        have hm_pos : (0 : ℤ) < m := by exact_mod_cast hord_pos
        have hm_zero : (-(m : ℂ)) = 0 := by simpa using hres
        have : (m : ℂ) = 0 := neg_eq_zero.mp hm_zero
        have : m = 0 := by exact_mod_cast this
        omega

/-- Borel–Carathéodory + Cauchy derivative estimate on `‖logDeriv g z‖` across
`1 / 2 + δ ≤ z.re ≤ 2` (`0 < δ ≤ 1 / 2`). -/
private lemma exists_logDeriv_poleRemovedZeta_bound :
    ∃ C_ld : ℝ, 1 ≤ C_ld ∧
      ∀ (F : Type) [Field F] [NumberField F] {g : ℂ → ℂ},
        IsContinuation F g →
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) →
        ∀ {δ : ℝ} {z : ℂ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 + δ ≤ z.re → z.re ≤ 2 →
          ‖logDeriv g z‖ ≤
            (C_ld / δ ^ 2) *
              ((Module.finrank ℚ F : ℝ) * (|z.im| + 1) +
                Real.log ((NumberField.discr F).natAbs : ℝ)) := by
  obtain ⟨C₁, hC₁_ge2, hC₁⟩ := exists_poleRemovedZeta_strip_growth_const
  let C_ld : ℝ := 48 * C₁
  refine ⟨C_ld, by dsimp [C_ld]; linarith, ?_⟩
  intro F _ _ g hg hcrit δ z hδ_pos hδ_le hre_lo hre_hi
  obtain ⟨hg_upper, hg_lower⟩ := hC₁ F hg
  let y : ℝ := z.im
  let c : ℂ := 2 + (y : ℂ) * Complex.I
  have hgc_ne : g c ≠ 0 :=
    poleRemovedZeta_ne_zero_of_one_half_lt_re hg hcrit (by simp [c]; norm_num)
  let h : ℂ → ℂ := fun w => g (c + w) / g c
  have hh0 : h 0 = 1 := by simp [h, div_self hgc_ne]
  have hh_diff : Differentiable ℂ h :=
    (hg.entire.comp (differentiable_const c |>.add differentiable_id)).div_const (g c)
  have hh_deriv_diff : Differentiable ℂ (deriv h) :=
    fun w => (hh_diff.analyticAt w).deriv.differentiableAt
  let U : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  have hh_ne_U : ∀ w ∈ U, h w ≠ 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_re : -3 / 2 < w.re := by
      have hlt : |w.re| < 3 / 2 := (Complex.abs_re_le_norm w).trans_lt hw
      linarith [(abs_lt.mp hlt).1]
    have hcw_re : 1 / 2 < (c + w).re := by simp [c]; linarith
    exact div_ne_zero (poleRemovedZeta_ne_zero_of_one_half_lt_re hg hcrit hcw_re) hgc_ne
  -- Construct holomorphic branch `L_log` of `log h` on `U` with `L_log 0 = 0`
  have hld_diffOn : DifferentiableOn ℂ (logDeriv h) U := by
    change DifferentiableOn ℂ (fun w => deriv h w / h w) U
    exact hh_deriv_diff.differentiableOn.div hh_diff.differentiableOn hh_ne_U
  obtain ⟨L_log, hL0, hL_deriv⟩ := hld_diffOn.isExactOn_ball.with_val_at 0 0
  have hL_diffOn : DifferentiableOn ℂ L_log U :=
    fun w hw => (hL_deriv w hw).differentiableAt.differentiableWithinAt
  -- Verify `h w = Complex.exp (L_log w)` for all `w ∈ U` along radial segments
  have hh_eq_exp : ∀ w ∈ U, h w = Complex.exp (L_log w) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    let q : ℂ → ℂ := fun u => h u * Complex.exp (-L_log u)
    have hq_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ U := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · simpa using hw
      · rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
        · simp [← hw0]
        · exact (mul_lt_of_lt_one_left hw_pos ht_lt).trans hw
    have hq_deriv_zero : ∀ u ∈ U, HasDerivAt q 0 u := by
      intro u hu
      have hd1 : HasDerivAt h (deriv h u) u := (hh_diff u).hasDerivAt
      have hd2 : HasDerivAt (fun v => Complex.exp (-L_log v))
          (Complex.exp (-L_log u) * (-(logDeriv h u))) u :=
        ((hL_deriv u hu).neg).cexp
      have hd := hd1.mul hd2
      convert hd using 1
      rw [logDeriv, Pi.div_apply]
      have hne := hh_ne_U u hu
      field_simp [hne]
      ring
    have hγ_re_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (q ((s : ℂ) * w)).re) 0 t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have hcomp := (hq_deriv_zero ((t : ℂ) * w) (hq_seg t ht)).scomp t hlin
      have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [Function.comp_def] using hre_d
    have hγ_im_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (q ((s : ℂ) * w)).im) 0 t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have hcomp := (hq_deriv_zero ((t : ℂ) * w) (hq_seg t ht)).scomp t hlin
      have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [Function.comp_def] using him_d
    have hγ_const : q ((1 : ℝ) * w) = q ((0 : ℝ) * w) := by
      have hre : (q ((1 : ℝ) * w)).re = (q ((0 : ℝ) * w)).re := by
        have hcont : ContinuousOn (fun s : ℝ => (q ((s : ℂ) * w)).re) (Set.Icc 0 1) :=
          fun t ht => (hγ_re_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨c_t, hc_mem, hc_t⟩ := exists_deriv_eq_slope
          (fun s : ℝ => (q ((s : ℂ) * w)).re) zero_lt_one hcont
          (fun t ht => (hγ_re_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hd0 : deriv (fun s : ℝ => (q ((s : ℂ) * w)).re) c_t = 0 :=
          (hγ_re_deriv c_t (Set.Ioo_subset_Icc_self hc_mem)).deriv
        rw [hd0] at hc_t
        linarith
      have him : (q ((1 : ℝ) * w)).im = (q ((0 : ℝ) * w)).im := by
        have hcont : ContinuousOn (fun s : ℝ => (q ((s : ℂ) * w)).im) (Set.Icc 0 1) :=
          fun t ht => (hγ_im_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨c_t, hc_mem, hc_t⟩ := exists_deriv_eq_slope
          (fun s : ℝ => (q ((s : ℂ) * w)).im) zero_lt_one hcont
          (fun t ht => (hγ_im_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hd0 : deriv (fun s : ℝ => (q ((s : ℂ) * w)).im) c_t = 0 :=
          (hγ_im_deriv c_t (Set.Ioo_subset_Icc_self hc_mem)).deriv
        rw [hd0] at hc_t
        linarith
      exact Complex.ext hre him
    have hγ0 : q ((0 : ℝ) * w) = 1 := by simp [q, hh0, hL0]
    have hγ1 : q ((1 : ℝ) * w) = h w * Complex.exp (-L_log w) := by simp [q]
    rw [hγ1, hγ0] at hγ_const
    calc
      h w = (h w * Complex.exp (-L_log w)) * Complex.exp (L_log w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (L_log w) := by rw [hγ_const, one_mul]
  -- Bound `(L_log w).re ≤ M_y` on `U`
  let K_factor : ℝ := (Module.finrank ℚ F : ℝ) * (|y| + 1) +
    Real.log ((NumberField.discr F).natAbs : ℝ)
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hlog_discr_nn : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  have hK_pos : 0 < K_factor := by dsimp [K_factor]; nlinarith [abs_nonneg y]
  let M_y : ℝ := 4 * C₁ * K_factor
  have hM_pos : 0 < M_y := by dsimp [M_y]; positivity
  have hL_re_le : Set.MapsTo L_log U {u : ℂ | u.re ≤ M_y} := by
    intro w hw
    change (L_log w).re ≤ M_y
    have hexp_eq := hh_eq_exp w hw
    have hnorm_exp : ‖h w‖ = Real.exp (L_log w).re := by
      rw [hexp_eq, Complex.norm_exp]
    have hre_eq : (L_log w).re = Real.log ‖g (c + w)‖ - Real.log ‖g c‖ := by
      have : Real.log ‖h w‖ = (L_log w).re := by rw [hnorm_exp, Real.log_exp]
      rw [← this, show h w = g (c + w) / g c from rfl, norm_div]
      have h1 : g (c + w) ≠ 0 := fun h0 => hh_ne_U w hw (by simp [h, h0])
      exact Real.log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr hgc_ne)
    rw [hre_eq]
    have hw_norm : ‖w‖ < 3 / 2 := by simpa [U] using hw
    have hcw_lo : 1 / 2 ≤ (c + w).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm.le)).1
      simp [c]; linarith
    have hcw_hi : (c + w).re ≤ 4 := by
      have := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm.le)).2
      simp [c]; linarith
    have hcw_im : |(c + w).im| ≤ |y| + 2 := by
      have him_w : |w.im| ≤ 3 / 2 := (Complex.abs_im_le_norm w).trans hw_norm.le
      have : (c + w).im = y + w.im := by simp [c]
      rw [this]
      linarith [abs_add_le y w.im]
    have hup : Real.log ‖g (c + w)‖ ≤
        C₁ * ((Module.finrank ℚ F : ℝ) * (|y| + 3) +
          Real.log ((NumberField.discr F).natAbs : ℝ)) := by
      have h1 : g (c + w) ≠ 0 := fun h0 => hh_ne_U w hw (by simp [h, h0])
      have hg_le := hg_upper (c + w) hcw_lo hcw_hi
      have hlog_le := Real.log_le_log (norm_pos_iff.mpr h1) hg_le
      rw [Real.log_exp] at hlog_le
      refine hlog_le.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (by linarith [hcw_im]) (Nat.cast_nonneg _)) _
    have hlo : -C₁ * (Module.finrank ℚ F : ℝ) ≤ Real.log ‖g c‖ := by
      have hlog_ge := Real.log_le_log (Real.exp_pos _) (hg_lower y)
      rwa [Real.log_exp] at hlog_ge
    dsimp [M_y, K_factor]
    nlinarith [abs_nonneg y]
  -- Apply Borel–Carathéodory on `ball 0 (3 / 2)` and Cauchy's estimate on `ball w₀ (δ / 2)`
  let w₀ : ℂ := ((z.re - 2 : ℝ) : ℂ)
  have hcw₀ : c + w₀ = z := by
    apply Complex.ext
    · simp [c, w₀]
    · simp [c, w₀, y]
  have hw₀_norm : ‖w₀‖ ≤ 3 / 2 - δ := by
    dsimp [w₀]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hball_sub : Metric.closedBall w₀ (δ / 2) ⊆ U := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have := norm_add_le w₀ (w - w₀)
    rw [add_sub_cancel] at this
    linarith
  have hdiff_cl : DiffContOnCl ℂ L_log (Metric.ball w₀ (δ / 2)) := by
    refine ⟨hL_diffOn.mono (Metric.ball_subset_closedBall.trans hball_sub), ?_⟩
    rw [closure_ball w₀ (by positivity : (δ / 2) ≠ 0)]
    exact hL_diffOn.continuousOn.mono hball_sub
  have hsphere_le : ∀ w ∈ Metric.sphere w₀ (δ / 2), ‖L_log w‖ ≤ 6 * M_y / δ := by
    intro w hw
    have hw_U : w ∈ U := hball_sub (Metric.sphere_subset_closedBall hw)
    have hbc := Complex.borelCaratheodory_zero hM_pos hL_diffOn hL_re_le
      (by norm_num : (0 : ℝ) < 3 / 2) hw_U hL0
    have hw_norm_le : ‖w‖ ≤ 3 / 2 - δ / 2 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have := norm_add_le w₀ (w - w₀)
      rw [add_sub_cancel, hw] at this
      linarith
    have hw_norm_lt : ‖w‖ ≤ 3 / 2 := by linarith
    have hden_ge : δ / 2 ≤ 3 / 2 - ‖w‖ := by linarith
    calc
      ‖L_log w‖ ≤ 2 * M_y * ‖w‖ / (3 / 2 - ‖w‖) := hbc
      _ ≤ 2 * M_y * (3 / 2) / (δ / 2) := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_ge
      _ = 6 * M_y / δ := by field_simp; ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := w₀) (R := δ / 2) (C := 6 * M_y / δ) (by positivity) hdiff_cl hsphere_le
  -- Relate `deriv L_log w₀` to `logDeriv g z`
  have hw₀_U : w₀ ∈ U := hball_sub (Metric.mem_closedBall_self (by positivity))
  have hderiv_L : deriv L_log w₀ = logDeriv h w₀ := (hL_deriv w₀ hw₀_U).deriv
  have hld_eq : logDeriv h w₀ = logDeriv g z := by
    dsimp [logDeriv, h]
    have hd_comp : HasDerivAt (fun w => g (c + w) / g c) (deriv g (c + w₀) / g c) w₀ := by
      have h1 : HasDerivAt (fun w => c + w) 1 w₀ := by
        simpa using (hasDerivAt_id w₀).const_add c
      have h2 := ((hg.entire (c + w₀)).hasDerivAt.comp w₀ h1).div_const (g c)
      simpa using h2
    rw [hd_comp.deriv, hcw₀]
    exact div_div_div_cancel_right₀ hgc_ne _ _
  rw [← hld_eq, ← hderiv_L]
  calc
    ‖deriv L_log w₀‖ ≤ (6 * M_y / δ) / (δ / 2) := hcauchy
    _ = (C_ld / δ ^ 2) * K_factor := by
        dsimp [M_y, C_ld]
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        field_simp [hδ_ne]
        ring

/-! ## Section 4: Shifted Gaussian Contour Explicit Formula & Uniform Splitting-Prime Bounds -/

/-- Cauchy condensation upper bound `∑' n : ℕ, (n : ℝ) ^ (-1 - ε) ≤ 8 / ε` for `0 < ε ≤ 1`. -/
private lemma tsum_nat_rpow_neg_one_sub_le {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) ≤ 8 / ε := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-1 - ε)
  have hf_sum : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [Nat.cast_zero]
    exact Real.zero_rpow (by linarith)
  have hf_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn) (by linarith)
  let r : ℝ := (2 : ℝ) ^ (-ε)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε_pos)
  -- Show `ε / 8 ≤ 1 - r` using `Real.log 2 ≥ 1 / 2` (`exp (1 / 2) ≤ 2` since `(1 + 1/2)^2 ...` or `exp_le`)
  have h1_sub_r : ε / 8 ≤ 1 - r := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le zero_lt_two]
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have hu_pos : 0 < ε * Real.log 2 := mul_pos hε_pos (by linarith)
    have hu_le1 : ε * Real.log 2 ≤ 1 := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos zero_lt_two
        linarith
      nlinarith
    have hr_eq : r = (Real.exp (ε * Real.log 2))⁻¹ := by
      dsimp [r]
      rw [Real.rpow_def_of_pos zero_lt_two,
        show Real.log 2 * -ε = -(ε * Real.log 2) by ring, Real.exp_neg]
    have hexp_ge : 1 + ε * Real.log 2 ≤ Real.exp (ε * Real.log 2) :=
      Real.add_one_le_exp (ε * Real.log 2) |> fun h => by linarith
    have hr_le : r ≤ (1 + ε * Real.log 2)⁻¹ :=
      hr_eq ▸ inv_anti₀ (by linarith) hexp_ge
    have hinv_le : (1 + ε * Real.log 2)⁻¹ ≤ 1 - (ε * Real.log 2) / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    nlinarith
  -- Bound partial sums `∑ k ∈ range (2 ^ N), f k ≤ 8 / ε` via `Finset.le_sum_condensed`
  have hpow_le : ∀ N : ℕ, (∑ k ∈ Finset.range (2 ^ N), f k) ≤ 8 / ε := by
    intro N
    have hcond := Finset.le_sum_condensed hf_anti N
    rw [hf0, zero_add] at hcond
    have hterm_eq : ∀ k : ℕ, (2 ^ k) • f (2 ^ k) = r ^ k := by
      intro k
      rw [nsmul_eq_mul]
      dsimp [f, r]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two,
        show (k : ℝ) + (k : ℝ) * (-1 - ε) = -ε * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hgeom : (∑ k ∈ Finset.range N, r ^ k) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne, div_eq_mul_inv]
      have h1 : 1 - r ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hr_nn N)
      have h2 : r ^ N - 1 = -(1 - r ^ N) := by ring
      have h3 : r - 1 = -(1 - r) := by ring
      rw [h2, h3, ← div_eq_mul_inv, neg_div_neg_eq, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) h1
    calc
      (∑ k ∈ Finset.range (2 ^ N), f k)
        ≤ ∑ k ∈ Finset.range N, (2 ^ k) • f (2 ^ k) := hcond
      _ = ∑ k ∈ Finset.range N, r ^ k := Finset.sum_congr rfl fun k _ => hterm_eq k
      _ ≤ (1 - r)⁻¹ := hgeom
      _ ≤ (ε / 8)⁻¹ := inv_anti₀ (by positivity) h1_sub_r
      _ = 8 / ε := one_div_div ε 8 ▸ inv_eq_one_div (ε / 8)
  -- Deduce `∑' n, f n ≤ 8 / ε` from `sum_le_tsum` / `tsum_le_of_sum_range_le`
  refine Real.tsum_le_of_sum_range_le hf_nn fun M => ?_
  have hM_lt : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  calc
    (∑ k ∈ Finset.range M, f k)
      ≤ ∑ k ∈ Finset.range (2 ^ M), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_lt) (fun k _ _ => hf_nn k)
    _ ≤ 8 / ε := hpow_le M

/-- Local Euler term `exp (-z * log (absNorm v))` for the trivial Hecke character on `F`. -/
private def trivEulerX {F : Type*} [Field F] [NumberField F] (v : FinPlace F) (z : ℂ) : ℂ :=
  Complex.exp (-z * Real.log (v.asIdeal.absNorm : ℝ))

/-- Local Euler denominator `1 - trivEulerX v z = (1 : Hecke F).eulerDen v z`. -/
private def trivEulerD {F : Type*} [Field F] [NumberField F] (v : FinPlace F) (z : ℂ) : ℂ :=
  1 + -trivEulerX v z

private lemma trivEulerD_eq_eulerDen {F : Type*} [Field F] [NumberField F]
    (v : FinPlace F) (z : ℂ) :
    trivEulerD v z = (1 : Hecke F).eulerDen v z := by
  have hpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (zero_lt_one.trans this)
  rw [Hecke.eulerDen, Hecke.euler_one, IntermediateField.coe_one, one_mul,
    ← Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm _ (-z)]
  simp [trivEulerD, trivEulerX, sub_eq_add_neg]

/-- Higher-power and higher-residue-degree local correction term at `v : FinPlace F`. -/
private def trivErrLoc {F : Type*} [Field F] [NumberField F] (v : FinPlace F) (z : ℂ) : ℂ :=
  Real.log (v.asIdeal.absNorm : ℝ) *
    (trivEulerX v z) ^ (if v.f = 1 then 2 else 1 : ℕ) / trivEulerD v z

/-- Prime-fiber higher-power/higher-degree correction `∑_{v | p} trivErrLoc v z`. -/
private def trivErrPrime (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) (z : ℂ) : ℂ :=
  ∑ v ∈ pPlaces F p.val, trivErrLoc v z

/-- Global higher-power/higher-degree correction `∑' p, trivErrPrime F p z`. -/
private def trivErrTotal (F : Type*) [Field F] [NumberField F] (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, trivErrPrime F p z

/-- Holomorphy on `{z : ℂ | 1 / 2 < z.re}`, quantitative `[F : ℚ] / δ ^ 2` bound on
`1 / 2 + δ ≤ z.re`, and right-half-plane Dirichlet series identity for `trivErrTotal F`. -/
private lemma exists_trivErrTotal_properties :
    ∃ C_err : ℝ, 1 ≤ C_err ∧
      ∀ (F : Type) [Field F] [NumberField F] {g : ℂ → ℂ},
        IsContinuation F g →
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) →
          DifferentiableOn ℂ (trivErrTotal F) {z : ℂ | 1 / 2 < z.re} ∧
          (∀ {δ : ℝ} {z : ℂ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 + δ ≤ z.re →
            ‖trivErrTotal F z‖ ≤ (C_err / δ ^ 2) * (Module.finrank ℚ F : ℝ)) ∧
          Gaussian.AtTwo
            (fun z : ℂ => (z - 1)⁻¹ - logDeriv g z - trivErrTotal F z)
            (fun p : Nat.Primes => ((ones F p).card : ℝ) * (Real.log p.val / p.val)) := by
  let c_d : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_d_pos : 0 < c_d :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  let C_err : ℝ := max 1 (32 / c_d)
  refine ⟨C_err, le_max_left _ _, ?_⟩
  intro F _ _ g hg hcrit
  -- Helper properties of `trivEulerX` and `trivEulerD`
  have hv_norm_ge2 : ∀ v : FinPlace F, (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    intro v
    have : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast this
  have hx_norm : ∀ (v : FinPlace F) (z : ℂ),
      ‖trivEulerX v z‖ = (v.asIdeal.absNorm : ℝ) ^ (-z.re) := by
    intro v z
    have hpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := zero_lt_two.trans_le (hv_norm_ge2 v)
    rw [trivEulerX, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
      Real.rpow_def_of_pos hpos, mul_comm]
  have hd_lower : ∀ (v : FinPlace F) {z : ℂ}, 1 / 2 ≤ z.re → c_d ≤ ‖trivEulerD v z‖ := by
    intro v z hz
    have hpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := zero_lt_two.trans_le (hv_norm_ge2 v)
    have htri := norm_add_le (trivEulerD v z) (trivEulerX v z)
    have hsum1 : trivEulerD v z + trivEulerX v z = 1 := by simp [trivEulerD]
    rw [hsum1, norm_one, hx_norm] at htri
    have hx_le : (v.asIdeal.absNorm : ℝ) ^ (-z.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hv_norm_ge2 v]) (neg_le_neg hz)).trans
        (Real.rpow_le_rpow_of_nonpos zero_lt_two (hv_norm_ge2 v) (by norm_num))
    dsimp [c_d]
    linarith
  -- Pointwise local error bound for any `0 < ε` and `1 / 2 + 2 * ε ≤ z.re`
  have herr_loc_bound : ∀ {ε : ℝ} (hε : 0 < ε) (v : FinPlace F) {z : ℂ},
      1 / 2 + 2 * ε ≤ z.re →
        ‖trivErrLoc v z‖ ≤ (1 / ε / c_d) * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
    intro ε hε v z hz
    let j : ℕ := if v.f = 1 then 2 else 1
    have hv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := zero_lt_two.trans_le (hv_norm_ge2 v)
    have hp_gt1 : (1 : ℝ) < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.prop.one_lt
    rw [trivErrLoc, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [hv_norm_ge2 v])), hx_norm]
    have hx_le : (v.asIdeal.absNorm : ℝ) ^ (-z.re) ≤
        (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 + 2 * ε)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hv_norm_ge2 v]) (neg_le_neg hz)
    calc
      Real.log (v.asIdeal.absNorm : ℝ) * ((v.asIdeal.absNorm : ℝ) ^ (-z.re)) ^ j /
          ‖trivEulerD v z‖
        ≤ ((v.asIdeal.absNorm : ℝ) ^ ε / ε) *
            ((v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 + 2 * ε))) ^ j / c_d := by
          gcongr
          · exact Real.log_le_rpow_div hv_pos.le hε
          · exact hd_lower v (by linarith)
      _ = (1 / ε / c_d) * (v.asIdeal.absNorm : ℝ) ^ (ε + -(1 / 2 + 2 * ε) * (j : ℝ)) := by
          rw [Real.rpow_add hv_pos, Real.rpow_mul_natCast hv_pos.le]
          ring
      _ ≤ (1 / ε / c_d) * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
          have habs_eq : (v.asIdeal.absNorm : ℝ) = (v.resPrime.val : ℝ) ^ v.f := by
            exact_mod_cast v.absNorm_eq
          rw [habs_eq, ← Real.rpow_natCast_mul (by positivity)]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_)
            (by positivity)
          dsimp [j]
          split
          · next hf1 => rw [hf1]; push_cast; linarith
          · have hf2 : (2 : ℝ) ≤ (v.f : ℝ) := by
              exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
            nlinarith
  have herr_prime_bound : ∀ {ε : ℝ} (hε : 0 < ε) (p : Nat.Primes) {z : ℂ},
      1 / 2 + 2 * ε ≤ z.re →
        ‖trivErrPrime F p z‖ ≤
          (Module.finrank ℚ F : ℝ) * ((1 / ε / c_d) * (p.val : ℝ) ^ (-1 - 2 * ε)) := by
    intro ε hε p z hz
    dsimp [trivErrPrime]
    refine (norm_sum_le_of_le _
      (n := fun _ => (1 / ε / c_d) * (p.val : ℝ) ^ (-1 - 2 * ε)) fun v hv => ?_).trans ?_
    · have hp_eq : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      exact hp_eq ▸ herr_loc_bound hε v hz
    · rw [Finset.sum_const, nsmul_eq_mul]
      have : Fact p.val.Prime := ⟨p.prop⟩
      have hcard : ((pPlaces F p.val).card : ℝ) ≤ Module.finrank ℚ F := by
        exact_mod_cast card_pPlaces_le F p.val
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- 1. `DifferentiableOn ℂ (trivErrTotal F) {z : ℂ | 1 / 2 < z.re}`
  have hdiff_E : DifferentiableOn ℂ (trivErrTotal F) {z : ℂ | 1 / 2 < z.re} := by
    intro z₀ (hz₀ : 1 / 2 < z₀.re)
    let ε : ℝ := (z₀.re - 1 / 2) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    let W : Set ℂ := {z : ℂ | 1 / 2 + 2 * ε < z.re}
    have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
    have hz₀_W : z₀ ∈ W := by change 1 / 2 + 2 * ε < z₀.re; dsimp [ε]; linarith
    let maj : Nat.Primes → ℝ := fun p =>
      (Module.finrank ℚ F : ℝ) * ((1 / ε / c_d) * (p.val : ℝ) ^ (-1 - 2 * ε))
    have hmaj_sum : Summable maj :=
      (((Real.summable_nat_rpow.mpr (by linarith)).subtype Nat.Prime).mul_left _).mul_left _
    have hdiff_W : DifferentiableOn ℂ (trivErrTotal F) W := by
      refine Complex.differentiableOn_tsum_of_summable_norm hmaj_sum ?_ hW_open ?_
      · intro p
        refine DifferentiableOn.fun_sum fun v _ => ?_
        unfold trivErrLoc
        refine DifferentiableOn.div (by unfold trivEulerX; fun_prop)
          (by unfold trivEulerD trivEulerX; fun_prop) ?_
        intro z (hz : 1 / 2 + 2 * ε < z.re)
        exact norm_pos_iff.mp (hc_d_pos.trans_le (hd_lower v (by linarith)))
      · intro p z (hz : 1 / 2 + 2 * ε < z.re)
        exact herr_prime_bound hε p hz.le
    exact (hdiff_W.differentiableAt (hW_open.mem_nhds hz₀_W)).differentiableWithinAt
  -- 2. Quantitative `[F : ℚ] / δ ^ 2` bound for `1 / 2 + δ ≤ z.re` (`0 < δ ≤ 1 / 2`)
  have hbound_E : ∀ {δ : ℝ} {z : ℂ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 + δ ≤ z.re →
      ‖trivErrTotal F z‖ ≤ (C_err / δ ^ 2) * (Module.finrank ℚ F : ℝ) := by
    intro δ z hδ_pos hδ_le hz
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have h2ε_le1 : 2 * ε ≤ 1 := by dsimp [ε]; linarith
    have hz_ε : 1 / 2 + 2 * ε ≤ z.re := by dsimp [ε]; linarith
    let maj_nat : ℕ → ℝ := fun n => (n : ℝ) ^ (-1 - 2 * ε)
    have hsum_nat : Summable maj_nat := Real.summable_nat_rpow.mpr (by linarith)
    have hsum_p : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-1 - 2 * ε)) :=
      hsum_nat.subtype Nat.Prime
    let maj_p : Nat.Primes → ℝ := fun p =>
      (Module.finrank ℚ F : ℝ) * ((1 / ε / c_d) * (p.val : ℝ) ^ (-1 - 2 * ε))
    have hmaj_sum : Summable maj_p := (hsum_p.mul_left _).mul_left _
    have hterm_le : ∀ p : Nat.Primes, ‖trivErrPrime F p z‖ ≤ maj_p p :=
      fun p => herr_prime_bound hε_pos p hz_ε
    have htsum_norm : ‖trivErrTotal F z‖ ≤ ∑' p : Nat.Primes, maj_p p :=
      (norm_tsum_le_tsum_norm (hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans
        (Summable.tsum_le_tsum hterm_le
          (hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hmaj_sum)
    have hsub_le :
        (∑' p : Nat.Primes, (p.val : ℝ) ^ (-1 - 2 * ε)) ≤ 8 / (2 * ε) := by
      refine (hsum_p.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) (fun _ => le_rfl) hsum_nat).trans ?_
      exact tsum_nat_rpow_neg_one_sub_le (by positivity) h2ε_le1
    calc
      ‖trivErrTotal F z‖ ≤ ∑' p : Nat.Primes, maj_p p := htsum_norm
      _ = (Module.finrank ℚ F : ℝ) * ((1 / ε / c_d) *
            ∑' p : Nat.Primes, (p.val : ℝ) ^ (-1 - 2 * ε)) := by
          dsimp [maj_p]
          rw [tsum_mul_left, tsum_mul_left]
      _ ≤ (Module.finrank ℚ F : ℝ) * ((1 / ε / c_d) * (8 / (2 * ε))) := by
          gcongr
      _ = ((16 / c_d) / δ ^ 2) * (Module.finrank ℚ F : ℝ) := by
          dsimp [ε]
          have hδ_ne : δ ≠ 0 := hδ_pos.ne'
          have hcd_ne : c_d ≠ 0 := hc_d_pos.ne'
          field_simp [hδ_ne, hcd_ne]
          ring
      _ ≤ (C_err / δ ^ 2) * (Module.finrank ℚ F : ℝ) := by
          have h16_le : 16 / c_d ≤ C_err := by
            have : 16 / c_d ≤ 32 / c_d := by gcongr; norm_num
            exact this.trans (le_max_right _ _)
          gcongr
  -- 3. `Gaussian.AtTwo` on `z.re = 2`
  refine ⟨hdiff_E, hbound_E, ?_⟩
  intro z hz_re
  have hz1 : 1 < z.re := by linarith
  -- Log-derivative of Euler product of `(1 : Hecke F).L ∅` at `z`
  let W : Set ℂ := {u : ℂ | (3 / 2 : ℝ) < u.re}
  have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hz_W : z ∈ W := by change (3 / 2 : ℝ) < z.re; linarith
  have hm_prod : MultipliableLocallyUniformlyOn (trivEulerD (F := F)) W := by
    refine Summable.multipliableLocallyUniformlyOn_one_add hW_open
      (FinPlace.summable_absNorm F (by norm_num : (1 : ℝ) < 3 / 2))
      (Eventually.of_forall fun v u (hu : (3 / 2 : ℝ) < u.re) => ?_)
      (fun _ => by unfold trivEulerX; fun_prop)
    rw [norm_neg, hx_norm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hv_norm_ge2 v]) (neg_le_neg hu.le)
  have hL_ne : ∀ u ∈ W, (1 : Hecke F).L ∅ u ≠ 0 :=
    fun u (hu : (3 / 2 : ℝ) < u.re) => (1 : Hecke F).L_ne_zero ∅ (by linarith)
  have hhasProd_W : HasProdLocallyUniformlyOn (trivEulerD (F := F)) ((1 : Hecke F).L ∅)⁻¹ W := by
    apply TendstoLocallyUniformlyOn.congr_right hm_prod.hasProdLocallyUniformlyOn
    intro u (hu : (3 / 2 : ℝ) < u.re)
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace F => (trivEulerD v u)⁻¹) ((1 : Hecke F).L ∅ u) := by
      simp_rw [trivEulerD_eq_eulerDen]
      exact (1 : Hecke F).L_empty_hasProd (by linarith)
    refine (Tendsto.inv₀ h' (hL_ne u hu)).congr fun T => ?_
    simp
  have hld_sum :
      HasSum (fun v : FinPlace F => logDeriv (trivEulerD v) z)
        (logDeriv ((1 : Hecke F).L ∅)⁻¹ z) := by
    refine (Complex.logDeriv_tendsto hW_open hz_W hhasProd_W
      (Eventually.of_forall fun v => by unfold trivEulerD trivEulerX; fun_prop)
      (inv_ne_zero (hL_ne z hz_W))).congr fun T => ?_
    exact logDeriv_fun_prod (f := trivEulerD (F := F))
      (fun v _ => norm_pos_iff.mp (hc_d_pos.trans_le (hd_lower v (by linarith))))
      (fun _ _ => by unfold trivEulerD trivEulerX; fun_prop)
  -- Fiber `hld_sum` over `p : Nat.Primes`
  let eev : ((p : Nat.Primes) × ↥(pPlaces F p.val)) ≃ FinPlace F :=
    (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
      mem_pPlaces.trans Subtype.ext_iff.symm).trans
      (Equiv.sigmaFiberEquiv FinPlace.resPrime)
  have hld_fiber :
      HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces F p.val, logDeriv (trivEulerD v) z)
        (logDeriv ((1 : Hecke F).L ∅)⁻¹ z) := by
    refine (eev.hasSum_iff.mpr hld_sum).sigma fun p => ?_
    rw [← Finset.sum_attach]
    exact hasSum_fintype _
  have herr_summable : Summable (fun p : Nat.Primes => trivErrPrime F p z) := by
    let maj_p : Nat.Primes → ℝ := fun p =>
      (Module.finrank ℚ F : ℝ) * ((1 / (1 / 4 : ℝ) / c_d) * (p.val : ℝ) ^ (-1 - 2 * (1 / 4 : ℝ)))
    have hmaj : Summable maj_p :=
      (((Real.summable_nat_rpow.mpr (by norm_num)).subtype Nat.Prime).mul_left _).mul_left _
    exact hmaj.of_norm_bounded fun p =>
      herr_prime_bound (by norm_num : (0 : ℝ) < 1 / 4) p (by linarith)
  -- Identify `logDeriv ((1 : Hecke F).L ∅)⁻¹ z = (z - 1)⁻¹ - logDeriv g z`
  have hld_L_eq : logDeriv ((1 : Hecke F).L ∅)⁻¹ z = (z - 1)⁻¹ - logDeriv g z := by
    have hne1 : z ≠ 1 := by intro h; rw [h] at hz_re; norm_num at hz_re
    have hgz_ne : g z ≠ 0 := poleRemovedZeta_ne_zero_of_one_half_lt_re hg hcrit (by linarith)
    let sub1 : ℂ → ℂ := fun u => u - 1
    have hEq_nhds : ((1 : Hecke F).L ∅)⁻¹ =ᶠ[𝓝 z] (sub1 * g⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hne1] with u _
      have hmero := congrFun hg.meromorphicZeta_eq_L u
      rw [meromorphicZeta] at hmero
      change ((1 : Hecke F).L ∅ u)⁻¹ = (u - 1) * (g u)⁻¹
      rw [← hmero, inv_div, div_eq_mul_inv]
    have hld_congr : logDeriv ((1 : Hecke F).L ∅)⁻¹ z =
        logDeriv (sub1 * g⁻¹) z := by
      simp only [logDeriv, Pi.div_apply, hEq_nhds.deriv_eq, hEq_nhds.eq_of_nhds]
    rw [hld_congr]
    have hd1 : DifferentiableAt ℂ sub1 z := by dsimp [sub1]; fun_prop
    have hd2 : DifferentiableAt ℂ g⁻¹ z := (hg.entire z).inv hgz_ne
    have hsub1_ne : sub1 z ≠ 0 := sub_ne_zero.mpr hne1
    have hg_inv_ne : g⁻¹ z ≠ 0 := inv_ne_zero hgz_ne
    have hmul_ld := logDeriv_mul (f := sub1) (g := g⁻¹) z hsub1_ne hg_inv_ne hd1 hd2
    have hinv_ld : logDeriv g⁻¹ z = -logDeriv g z := by
      have hd_inv : HasDerivAt g⁻¹ (-deriv g z / (g z) ^ 2) z :=
        (hg.entire z).hasDerivAt.inv hgz_ne
      change deriv g⁻¹ z / g⁻¹ z = -(deriv g z / g z)
      rw [hd_inv.deriv, Pi.inv_apply]
      field_simp [hgz_ne]
    have hid_ld : logDeriv sub1 z = (z - 1)⁻¹ := by
      rw [logDeriv, Pi.div_apply]
      have hd : HasDerivAt sub1 1 z := (hasDerivAt_id z).sub_const 1
      rw [hd.deriv, one_div]
    rw [hmul_ld, hid_ld, hinv_ld]
    ring
  dsimp only
  rw [← hld_L_eq]
  refine (hld_fiber.sub herr_summable.hasSum).congr_fun fun p => ?_
  dsimp only [trivErrPrime]
  rw [← Finset.sum_sub_distrib]
  -- Evaluate `logDeriv (trivEulerD v) z - trivErrLoc v z` for each `v ∈ pPlaces F p.val`
  have hv_diff : ∀ v : FinPlace F,
      logDeriv (trivEulerD v) z - trivErrLoc v z =
        if v.f = 1 then (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * trivEulerX v z else 0 := by
    intro v
    have hd_ne : trivEulerD v z ≠ 0 :=
      norm_pos_iff.mp (hc_d_pos.trans_le (hd_lower v (by linarith)))
    have hd_deriv : HasDerivAt (trivEulerD v)
        (trivEulerX v z * Real.log (v.asIdeal.absNorm : ℝ)) z := by
      unfold trivEulerD trivEulerX
      simpa [mul_assoc] using
        (((((hasDerivAt_id z).neg.mul_const (Real.log (v.asIdeal.absNorm : ℝ) : ℂ)).cexp).neg).const_add 1)
    rw [logDeriv, Pi.div_apply, hd_deriv.deriv, trivErrLoc]
    split
    · field_simp [hd_ne]
      unfold trivEulerD
      ring
    · field_simp [hd_ne]
      ring
  simp_rw [hv_diff, ← Finset.sum_filter]
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  have hexp_p : Complex.exp (Real.log p.val) = (p.val : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp_pos, Complex.ofReal_natCast]
  have hp_ne : (p.val : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hterm_eq : ∀ v ∈ (pPlaces F p.val).filter (fun v => v.f = 1),
      (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * trivEulerX v z =
        ((Real.log p.val : ℂ) / (p.val : ℂ)) * Complex.exp ((1 - z) * (Real.log p.val : ℂ)) := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    have habs_p : (v.asIdeal.absNorm : ℝ) = (p.val : ℝ) := by
      have : v.asIdeal.absNorm = p.val := by
        rw [v.absNorm_eq, mem_pPlaces.mp h1, h2, pow_one]
      exact_mod_cast this
    rw [trivEulerX, habs_p]
    have hexp_split :
        Complex.exp ((1 - z) * (Real.log p.val : ℂ)) =
          (p.val : ℂ) * Complex.exp (-z * (Real.log p.val : ℂ)) := by
      rw [show (1 - z) * (Real.log p.val : ℂ) =
        (Real.log p.val : ℂ) + (-z * (Real.log p.val : ℂ)) by ring,
        Complex.exp_add, hexp_p]
    rw [hexp_split]
    field_simp [hp_ne]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ones]

/-- Pointwise Gaussian domination `(|y| + 1) * exp (-y ^ 2 / 2) ≤ 4 * exp (-(1 / 4) * y ^ 2)`. -/
private lemma abs_add_one_mul_exp_neg_half_sq_le (y : ℝ) :
    (|y| + 1) * Real.exp (-(y ^ 2) / 2) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  have h1 : |y| + 1 ≤ 4 * (y ^ 2 / 4 + 1) := by
    have : 0 ≤ (|y| - 1 / 2) ^ 2 := sq_nonneg _
    have habs_sq : |y| ^ 2 = y ^ 2 := sq_abs y
    linarith
  have h2 : y ^ 2 / 4 + 1 ≤ Real.exp (y ^ 2 / 4) := Real.add_one_le_exp (y ^ 2 / 4)
  have hexp_split :
      Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2) / 2) = Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (|y| + 1) * Real.exp (-(y ^ 2) / 2)
      ≤ (4 * Real.exp (y ^ 2 / 4)) * Real.exp (-(y ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (Real.exp_pos _).le
    _ = 4 * (Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2) / 2)) := by ring
    _ = 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by rw [hexp_split]

set_option maxHeartbeats 600000 in
/-- Shifted Gaussian vertical-line explicit formula bound on `(F : Type)` under
`dedekindZeta_criticalLine`: for every `T ≥ 4` and `0 ≤ t ≤ T`,
`∑' p, w_F p * density 1 (log p - t) ≤ 1 + C_v * T ^ 2 * ([F : ℚ] + log |discr F|) * exp (-t / 2)`. -/
private lemma exists_shifted_gaussian_sum_bound :
    ∃ C_v : ℝ, 1 ≤ C_v ∧
      ∀ (F : Type) [Field F] [NumberField F] {T t : ℝ},
        4 ≤ T → 0 ≤ t → t ≤ T →
          HasSum
            (fun p : Nat.Primes =>
              ((ones F p).card : ℝ) * (Real.log p.val / p.val) *
                Gaussian.density 1 (Real.log p.val - t))
            (Gaussian.vertical
              (fun z : ℂ =>
                ((z - 1)⁻¹ - logDeriv (dedekindZeta_criticalLine F).choose z -
                  trivErrTotal F z) * Gaussian.kernel 1 t z)).re ∧
          (Gaussian.vertical
            (fun z : ℂ =>
              ((z - 1)⁻¹ - logDeriv (dedekindZeta_criticalLine F).choose z -
                trivErrTotal F z) * Gaussian.kernel 1 t z)).re ≤
            1 + C_v * T ^ 2 *
              ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ)) *
              Real.exp (-t / 2) := by
  obtain ⟨C_ld, hC_ld_ge1, hC_ld⟩ := exists_logDeriv_poleRemovedZeta_bound
  obtain ⟨C_err, hC_err_ge1, hC_err⟩ := exists_trivErrTotal_properties
  let I_gauss : ℝ := ∫ y : ℝ, Real.exp (-(1 / 4 : ℝ) * y ^ 2)
  have hI_gauss_nn : 0 ≤ I_gauss :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  let C_v : ℝ := 1 + 16 * (4 + C_ld + C_err) * Real.exp 2 * (I_gauss + 1)
  have hC_v_ge1 : 1 ≤ C_v := by
    dsimp [C_v]
    have : 0 ≤ 16 * (4 + C_ld + C_err) * Real.exp 2 * (I_gauss + 1) := by positivity
    linarith
  refine ⟨C_v, hC_v_ge1, ?_⟩
  intro F _ _ T t hT_ge4 ht_nn ht_le
  let g : ℂ → ℂ := (dedekindZeta_criticalLine F).choose
  obtain ⟨hg_diff, hg1_ne, hg_eq, hg_crit⟩ := (dedekindZeta_criticalLine F).choose_spec
  have hg : IsContinuation F g := ⟨hg_diff, hg1_ne, hg_eq⟩
  obtain ⟨hE_diff, hE_bound, hAtTwo⟩ := hC_err F hg hg_crit
  let F_clean : ℂ → ℂ := fun z => (z - 1)⁻¹ - logDeriv g z - trivErrTotal F z
  let w_F : Nat.Primes → ℝ := fun p => ((ones F p).card : ℝ) * (Real.log p.val / p.val)
  have hAtTwo' : Gaussian.AtTwo F_clean w_F := hAtTwo
  refine ⟨hAtTwo'.hasSum_density zero_lt_one t, ?_⟩
  -- Contour shift parameters `δ := 1 / T`, `a := 1 / 2 + δ`
  let δ : ℝ := 1 / T
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) hT_ge4
  have hδ_le_half : δ ≤ 1 / 2 := hδ_le_quarter.trans (by norm_num)
  let a : ℝ := 1 / 2 + δ
  have ha_lt1 : a < 1 := by dsimp [a]; linarith
  have ha_le2 : a ≤ 2 := by dsimp [a]; linarith
  let f_t : ℂ → ℂ := fun z => F_clean z * Gaussian.kernel 1 t z
  -- Differentiability of `F_clean` on `{z : ℂ | 1 / 2 < z.re} \ {1}`
  have hg_deriv_diff : Differentiable ℂ (deriv g) :=
    fun z => (hg_diff.analyticAt z).deriv.differentiableAt
  have hld_diffOn : DifferentiableOn ℂ (logDeriv g) {z : ℂ | 1 / 2 < z.re} := by
    change DifferentiableOn ℂ (fun z => deriv g z / g z) {z : ℂ | 1 / 2 < z.re}
    exact hg_deriv_diff.differentiableOn.div hg_diff.differentiableOn
      fun z hz => poleRemovedZeta_ne_zero_of_one_half_lt_re hg hg_crit hz
  have hreg_diffOn :
      DifferentiableOn ℂ (fun z => logDeriv g z + trivErrTotal F z) {z : ℂ | 1 / 2 < z.re} :=
    hld_diffOn.add hE_diff
  have hF_diffOn :
      DifferentiableOn ℂ F_clean ({z : ℂ | 1 / 2 < z.re} \ ({1} : Set ℂ)) := by
    have hinv_diffOn : DifferentiableOn ℂ (fun z : ℂ => (z - 1)⁻¹)
        ({z : ℂ | 1 / 2 < z.re} \ ({1} : Set ℂ)) := by
      refine DifferentiableOn.inv (by fun_prop) ?_
      intro z hz
      exact sub_ne_zero.mpr hz.2
    have hsub_eq : F_clean = fun z => (z - 1)⁻¹ - (logDeriv g z + trivErrTotal F z) := by
      funext z; dsimp [F_clean]; ring
    rw [hsub_eq]
    exact hinv_diffOn.sub (hreg_diffOn.mono Set.sdiff_subset)
  -- Pointwise bound on `F_clean z` for `a ≤ z.re ≤ 2` and `1 / 4 ≤ ‖z - 1‖`
  let K_F : ℝ := (Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ)
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hlog_discr_nn : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  have hK_F_ge1 : 1 ≤ K_F := by dsimp [K_F]; linarith
  have hF_bound : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → (1 / 4 : ℝ) ≤ ‖z - 1‖ →
      ‖F_clean z‖ ≤ (4 + C_ld + C_err) * T ^ 2 * K_F * (|z.im| + 1) := by
    intro z hre_lo hre_hi hz1_ge
    have hinv_le : ‖(z - 1)⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      calc
        ‖z - 1‖⁻¹ ≤ ((1 / 4 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hz1_ge
        _ = 4 := by norm_num
    have hld_le := hC_ld F hg hg_crit hδ_pos hδ_le_half hre_lo hre_hi
    have hE_le := hE_bound hδ_pos hδ_le_half hre_lo
    have hdiv_δ : ∀ A : ℝ, A / δ ^ 2 = A * T ^ 2 := by
      intro A
      dsimp [δ]
      have hT_ne : T ≠ 0 := by linarith
      field_simp [hT_ne]
    rw [hdiv_δ] at hld_le hE_le
    have htri : ‖F_clean z‖ ≤ ‖(z - 1)⁻¹‖ + ‖logDeriv g z‖ + ‖trivErrTotal F z‖ := by
      dsimp [F_clean]
      linarith [norm_sub_le ((z - 1)⁻¹ - logDeriv g z) (trivErrTotal F z),
        norm_sub_le (z - 1)⁻¹ (logDeriv g z)]
    have hT2_ge1 : 1 ≤ T ^ 2 := by nlinarith
    have him1_ge1 : 1 ≤ |z.im| + 1 := by linarith [abs_nonneg z.im]
    have h1 : 4 ≤ 4 * T ^ 2 * K_F * (|z.im| + 1) := by
      have hTK : 1 ≤ T ^ 2 * K_F := by nlinarith
      have : 1 ≤ T ^ 2 * K_F * (|z.im| + 1) := by nlinarith
      linarith
    have h2 : (C_ld * T ^ 2) *
        ((Module.finrank ℚ F : ℝ) * (|z.im| + 1) +
          Real.log ((NumberField.discr F).natAbs : ℝ)) ≤
        C_ld * T ^ 2 * K_F * (|z.im| + 1) := by
      have hinner :
          (Module.finrank ℚ F : ℝ) * (|z.im| + 1) +
            Real.log ((NumberField.discr F).natAbs : ℝ) ≤
          K_F * (|z.im| + 1) := by
        dsimp [K_F]
        nlinarith [abs_nonneg z.im]
      calc
        (C_ld * T ^ 2) *
            ((Module.finrank ℚ F : ℝ) * (|z.im| + 1) +
              Real.log ((NumberField.discr F).natAbs : ℝ))
          ≤ (C_ld * T ^ 2) * (K_F * (|z.im| + 1)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = C_ld * T ^ 2 * K_F * (|z.im| + 1) := by ring
    have h3 : (C_err * T ^ 2) * (Module.finrank ℚ F : ℝ) ≤
        C_err * T ^ 2 * K_F * (|z.im| + 1) := by
      have hinner : (Module.finrank ℚ F : ℝ) ≤ K_F * (|z.im| + 1) := by
        dsimp [K_F]
        nlinarith [abs_nonneg z.im]
      calc
        (C_err * T ^ 2) * (Module.finrank ℚ F : ℝ)
          ≤ (C_err * T ^ 2) * (K_F * (|z.im| + 1)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = C_err * T ^ 2 * K_F * (|z.im| + 1) := by ring
    linarith
  -- Residue identity `Rectangle.boundaryIntegral f_t a 2 (-H) H = 1` for all `H ≥ 1`
  have hrect_one : ∀ H : ℝ, 1 ≤ H → Rectangle.boundaryIntegral f_t a 2 (-H) H = 1 := by
    intro H hH
    have h1_in : (1 : ℂ) ∈ Rectangle.innerRect a 2 (-H) H := by
      simp only [Rectangle.innerRect, Complex.mem_reProdIm, Set.mem_Ioo,
        Complex.one_re, Complex.one_im]
      exact ⟨⟨ha_lt1, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
    have hsub_rect :
        (Rectangle.closedRect a 2 (-H) H \ (({1} : Finset ℂ) : Set ℂ)) ⊆
          ({z : ℂ | 1 / 2 < z.re} \ ({1} : Set ℂ)) := by
      intro z hz
      obtain ⟨hz_rect, hz_ne1⟩ := hz
      obtain ⟨hre_mem, _⟩ := Complex.mem_reProdIm.mp hz_rect
      rw [Set.uIcc_of_le ha_le2] at hre_mem
      refine ⟨?_, by simpa using hz_ne1⟩
      change 1 / 2 < z.re
      dsimp [a] at hre_mem
      linarith [hre_mem.1]
    have hf_diff_rect :
        DifferentiableOn ℂ f_t (Rectangle.closedRect a 2 (-H) H \ ({1} : Finset ℂ)) :=
      (hF_diffOn.mono hsub_rect).mul (Gaussian.differentiable_kernel 1 t).differentiableOn
    have hres1 :
        Tendsto (fun z : ℂ => f_t z * (z - 1)) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
      have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have h1_mem : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by change (1 / 2 : ℝ) < 1; norm_num
      have hreg_cont : ContinuousAt (fun z => logDeriv g z + trivErrTotal F z) 1 :=
        (hreg_diffOn.differentiableAt (hopen.mem_nhds h1_mem)).continuousAt
      have hker_cont : ContinuousAt (Gaussian.kernel 1 t) 1 :=
        (Gaussian.differentiable_kernel 1 t 1).continuousAt
      have hker1 : Gaussian.kernel 1 t 1 = 1 := by simp [Gaussian.kernel]
      have hlim_full :
          Tendsto
            (fun z : ℂ =>
              (1 - (logDeriv g z + trivErrTotal F z) * (z - 1)) * Gaussian.kernel 1 t z)
            (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
        have hsub0 : Tendsto (fun z : ℂ => z - 1) (𝓝 (1 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).continuousAt.tendsto
        have hprod := (tendsto_const_nhds (x := (1 : ℂ)).sub (hreg_cont.tendsto.mul hsub0)).mul
          hker_cont.tendsto
        simpa [hker1] using hprod
      refine (hlim_full.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
      dsimp [f_t, F_clean]
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp [hne]
      ring
    have hresidues := Rectangle.residues (s := ({1} : Finset ℂ)) (r := fun _ => (1 : ℂ))
      (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact h1_in)
      hf_diff_rect
      (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hres1)
    simpa using hresidues
  -- Bound the shifted left vertical edge `‖Rectangle.verticalEdge f_t a (-H) H‖` for all `H ≥ 1`
  have hleft_bound : ∀ H : ℝ, 1 ≤ H →
      ‖Rectangle.verticalEdge f_t a (-H) H‖ ≤
        16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss * T ^ 2 * K_F * Real.exp (-t / 2) := by
    intro H hH
    have hint_gauss : Integrable (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    let M_coeff : ℝ := 4 * (4 + C_ld + C_err) * Real.exp 2 * T ^ 2 * K_F * Real.exp (-t / 2)
    have hpoint : ∀ y : ℝ,
        ‖f_t (Rectangle.xy a y)‖ ≤ M_coeff * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      intro y
      rw [norm_mul]
      have hz1_ge : (1 / 4 : ℝ) ≤ ‖Rectangle.xy a y - 1‖ := by
        calc
          (1 / 4 : ℝ) ≤ 1 / 2 - δ := by linarith
          _ = |(Rectangle.xy a y - 1).re| := by
              rw [Complex.sub_re, Rectangle.xy_re, Complex.one_re,
                abs_of_nonpos (by dsimp [a]; linarith)]
              dsimp [a]; ring
          _ ≤ ‖Rectangle.xy a y - 1‖ := Complex.abs_re_le_norm _
      have hF_y := hF_bound (Rectangle.xy a y) (by simp) (by simp; exact ha_le2) hz1_ge
      rw [Rectangle.xy_im] at hF_y
      have hker_y :
          ‖Gaussian.kernel 1 t (Rectangle.xy a y)‖ ≤
            Real.exp 2 * Real.exp (-t / 2) * Real.exp (-(y ^ 2) / 2) := by
        rw [Gaussian.norm_kernel, Rectangle.xy_re, Rectangle.xy_im]
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h1 : (a - 1) * t ≤ -t / 2 + 1 := by
          have hdt : δ * t ≤ 1 := by
            dsimp [δ]
            rw [one_div_mul_eq_div, div_le_one (by linarith)]
            exact ht_le
          dsimp [a]
          linarith
        have h2 : (a - 1) ^ 2 ≤ 1 := by
          have : -(1 / 2 : ℝ) ≤ a - 1 ∧ a - 1 ≤ 0 := by dsimp [a]; constructor <;> linarith
          nlinarith
        linarith
      calc
        ‖F_clean (Rectangle.xy a y)‖ * ‖Gaussian.kernel 1 t (Rectangle.xy a y)‖
          ≤ ((4 + C_ld + C_err) * T ^ 2 * K_F * (|y| + 1)) *
              (Real.exp 2 * Real.exp (-t / 2) * Real.exp (-(y ^ 2) / 2)) :=
            mul_le_mul hF_y hker_y (norm_nonneg _) (by positivity)
        _ = ((4 + C_ld + C_err) * Real.exp 2 * T ^ 2 * K_F * Real.exp (-t / 2)) *
              ((|y| + 1) * Real.exp (-(y ^ 2) / 2)) := by ring
        _ ≤ ((4 + C_ld + C_err) * Real.exp 2 * T ^ 2 * K_F * Real.exp (-t / 2)) *
              (4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left (abs_add_one_mul_exp_neg_half_sq_le y) (by positivity)
        _ = M_coeff * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by dsimp [M_coeff]; ring
    rw [Rectangle.verticalEdge, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hle_H : -H ≤ H := by linarith
    have hint_interval :
        ‖∫ y in (-H)..H, f_t (Rectangle.xy a y)‖ ≤ M_coeff * I_gauss := by
      calc
        ‖∫ y in (-H)..H, f_t (Rectangle.xy a y)‖
          ≤ ∫ y in (-H)..H, ‖f_t (Rectangle.xy a y)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle_H
        _ ≤ ∫ y in (-H)..H, (M_coeff * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := by
            refine intervalIntegral.integral_mono_on hle_H ?_ (hint_gauss.const_mul M_coeff).intervalIntegrable
              (fun y _ => hpoint y)
            -- `y ↦ ‖f_t (xy a y)‖` is continuous on `[-H, H]`
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hle_H]
            refine continuous_norm.comp_continuousOn ?_
            refine (hF_diffOn.continuousOn.comp (by unfold Rectangle.xy; fun_prop) ?_).mul
              ((Gaussian.differentiable_kernel 1 t).continuous.continuousOn.comp
                (by unfold Rectangle.xy; fun_prop) (Set.mapsTo_univ _ _))
            intro y _
            refine ⟨by change 1 / 2 < (Rectangle.xy a y).re; simp [a]; linarith, ?_⟩
            change Rectangle.xy a y ≠ 1
            intro he
            have := congrArg Complex.re he
            simp at this
            linarith
        _ = M_coeff * ∫ y in Set.Ioc (-H) H, Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle_H]
        _ ≤ M_coeff * I_gauss := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp [M_coeff]; positivity)
            exact setIntegral_le_integral hint_gauss (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    calc
      ‖∫ y in (-H)..H, f_t (Rectangle.xy a y)‖ / (2 * π)
        ≤ (M_coeff * I_gauss) / 1 :=
          div_le_div₀ (by dsimp [M_coeff]; positivity) hint_interval zero_lt_one
            (by linarith [Real.two_le_pi])
      _ ≤ 4 * M_coeff * I_gauss := by
          rw [div_one]
          have : 0 ≤ M_coeff * I_gauss := by dsimp [M_coeff]; positivity
          linarith
      _ = 16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss * T ^ 2 * K_F * Real.exp (-t / 2) := by
          dsimp [M_coeff]; ring
  -- Show horizontal edges tend to `0` as `H → ∞`
  have hhoriz_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun H : ℝ => Rectangle.horizontalEdge f_t (sgn * H) a 2) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun H : ℝ =>
      (8 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
        Real.exp (-(1 / 4 : ℝ) * H ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
      rw [Rectangle.horizontalEdge, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hpoint_H : ∀ σ ∈ Set.Icc a 2,
          ‖f_t (Rectangle.xy σ (sgn * H))‖ ≤
            (4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
              Real.exp (-(1 / 4 : ℝ) * H ^ 2) := by
        intro σ hσ
        rw [norm_mul]
        have hz1_ge : (1 / 4 : ℝ) ≤ ‖Rectangle.xy σ (sgn * H) - 1‖ := by
          calc
            (1 / 4 : ℝ) ≤ 1 := by norm_num
            _ ≤ |sgn| * H := by rw [hsgn, one_mul]; exact hH
            _ = |(Rectangle.xy σ (sgn * H) - 1).im| := by
                rw [Complex.sub_im, Rectangle.xy_im, Complex.one_im, sub_zero, abs_mul,
                  abs_of_nonneg (by linarith : 0 ≤ H)]
            _ ≤ ‖Rectangle.xy σ (sgn * H) - 1‖ := Complex.abs_im_le_norm _
        have hF_σ := hF_bound (Rectangle.xy σ (sgn * H))
          (by simp; exact hσ.1) (by simp; exact hσ.2) hz1_ge
        rw [Rectangle.xy_im, abs_mul, hsgn, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ H)] at hF_σ
        have hker_σ :
            ‖Gaussian.kernel 1 t (Rectangle.xy σ (sgn * H))‖ ≤
              Real.exp (t + 2) * Real.exp (-(H ^ 2) / 2) := by
          rw [Gaussian.norm_kernel, Rectangle.xy_re, Rectangle.xy_im]
          have hsq : (sgn * H) ^ 2 = H ^ 2 := by
            rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
          rw [hsq, ← Real.exp_add, Real.exp_le_exp]
          have h1 : (σ - 1) * t ≤ t := by nlinarith [hσ.2]
          have h2 : (σ - 1) ^ 2 ≤ 1 := by
            have ha_pos : 0 ≤ a := by dsimp [a]; positivity
            have : -(1 : ℝ) ≤ σ - 1 ∧ σ - 1 ≤ 1 := by
              constructor <;> linarith [hσ.1, hσ.2]
            nlinarith
          linarith
        have hgauss_H := abs_add_one_mul_exp_neg_half_sq_le H
        rw [abs_of_nonneg (by linarith)] at hgauss_H
        calc
          ‖F_clean (Rectangle.xy σ (sgn * H))‖ *
              ‖Gaussian.kernel 1 t (Rectangle.xy σ (sgn * H))‖
            ≤ ((4 + C_ld + C_err) * T ^ 2 * K_F * (H + 1)) *
                (Real.exp (t + 2) * Real.exp (-(H ^ 2) / 2)) :=
              mul_le_mul hF_σ hker_σ (norm_nonneg _) (by positivity)
          _ = ((4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                ((H + 1) * Real.exp (-(H ^ 2) / 2)) := by ring
          _ ≤ ((4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                (4 * Real.exp (-(1 / 4 : ℝ) * H ^ 2)) :=
              mul_le_mul_of_nonneg_left hgauss_H (by positivity)
          _ = (4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                Real.exp (-(1 / 4 : ℝ) * H ^ 2) := by ring
      have hint_H :
          ‖∫ σ in a..2, f_t (Rectangle.xy σ (sgn * H))‖ ≤
            (2 - a) * ((4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
              Real.exp (-(1 / 4 : ℝ) * H ^ 2)) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
            Real.exp (-(1 / 4 : ℝ) * H ^ 2)) fun σ hσ => ?_).trans ?_
        · rw [Set.uIoc_of_le ha_le2] at hσ
          exact hpoint_H σ (Set.Ioc_subset_Icc_self hσ)
        · rw [abs_of_nonneg (by linarith)]
          exact le_of_eq (mul_comm _ _)
      calc
        ‖∫ σ in a..2, f_t (Rectangle.xy σ (sgn * H))‖ / (2 * π)
          ≤ ((2 - a) * ((4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
              Real.exp (-(1 / 4 : ℝ) * H ^ 2))) / 1 :=
            div_le_div₀ (by positivity) hint_H zero_lt_one (by linarith [Real.two_le_pi])
        _ ≤ (8 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
              Real.exp (-(1 / 4 : ℝ) * H ^ 2) := by
            rw [div_one]
            have h2a : 2 - a ≤ 2 := by dsimp [a]; linarith
            have hpos_r : 0 ≤ (4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                Real.exp (-(1 / 4 : ℝ) * H ^ 2) := by positivity
            calc
              (2 - a) * ((4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                  Real.exp (-(1 / 4 : ℝ) * H ^ 2))
                ≤ 2 * ((4 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                    Real.exp (-(1 / 4 : ℝ) * H ^ 2)) :=
                  mul_le_mul_of_nonneg_right h2a hpos_r
              _ = (8 * (4 + C_ld + C_err) * T ^ 2 * K_F * Real.exp (t + 2)) *
                    Real.exp (-(1 / 4 : ℝ) * H ^ 2) := by ring
    · -- `const * exp (-(1/4) * H^2) → 0` as `H → ∞`
      have hsq_atTop : Tendsto (fun H : ℝ => (1 / 4 : ℝ) * H ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_id)
      have hexp0 : Tendsto (fun H : ℝ => Real.exp (-(1 / 4 : ℝ) * H ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq_atTop
      simpa using hexp0.const_mul _
  -- Right vertical edge tends to `Gaussian.vertical f_t` as `H → ∞`
  have hright_tendsto :
      Tendsto (fun H : ℝ => Rectangle.verticalEdge f_t 2 (-H) H) atTop
        (𝓝 (Gaussian.vertical f_t)) := by
    unfold Rectangle.verticalEdge Gaussian.vertical
    have hint_v : Integrable (fun y : ℝ => f_t (Rectangle.xy 2 y)) := by
      simpa [Rectangle.xy] using hAtTwo'.integrable_vertical zero_lt_one t
    have htend_int := MeasureTheory.intervalIntegral_tendsto_integral hint_v
      tendsto_neg_atTop_atBot tendsto_id
    simpa [Rectangle.xy] using htend_int.div_const ((2 : ℂ) * π)
  -- Take `H → ∞` in `(verticalEdge f_t 2 (-H) H).re ≤ 1 + ‖verticalEdge f_t a (-H) H‖ + ...`
  have hbot_tend := hhoriz_tendsto (-1) (by simp)
  have htop_tend := hhoriz_tendsto 1 (by simp)
  have hlim_rhs :
      Tendsto
        (fun H : ℝ =>
          1 + 16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss * T ^ 2 * K_F * Real.exp (-t / 2) +
            ‖Rectangle.horizontalEdge f_t (-1 * H) a 2‖ +
            ‖Rectangle.horizontalEdge f_t (1 * H) a 2‖)
        atTop
        (𝓝 (1 + 16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss * T ^ 2 * K_F *
          Real.exp (-t / 2))) := by
    have h1 := hbot_tend.norm
    have h2 := htop_tend.norm
    rw [norm_zero] at h1 h2
    simpa using (tendsto_const_nhds.add h1).add h2
  have hre_tend :
      Tendsto (fun H : ℝ => (Rectangle.verticalEdge f_t 2 (-H) H).re) atTop
        (𝓝 (Gaussian.vertical f_t).re) :=
    (Complex.continuous_re.tendsto _).comp hright_tendsto
  have hle_lim :
      (Gaussian.vertical f_t).re ≤
        1 + 16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss * T ^ 2 * K_F *
          Real.exp (-t / 2) := by
    refine le_of_tendsto_of_tendsto hre_tend hlim_rhs ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    have hb := hrect_one H hH
    unfold Rectangle.boundaryIntegral at hb
    have hv2_eq :
        Rectangle.verticalEdge f_t 2 (-H) H =
          1 + Rectangle.verticalEdge f_t a (-H) H -
            Rectangle.horizontalEdge f_t (-H) a 2 +
            Rectangle.horizontalEdge f_t H a 2 := by
      linear_combination hb
    have hre_le :
        (Rectangle.verticalEdge f_t 2 (-H) H).re ≤
          1 + ‖Rectangle.verticalEdge f_t a (-H) H‖ +
            ‖Rectangle.horizontalEdge f_t (-1 * H) a 2‖ +
            ‖Rectangle.horizontalEdge f_t (1 * H) a 2‖ := by
      rw [hv2_eq]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, neg_one_mul, one_mul]
      have hA := Complex.re_le_norm (Rectangle.verticalEdge f_t a (-H) H)
      have hB := (abs_le.mp (Complex.abs_re_le_norm (Rectangle.horizontalEdge f_t (-H) a 2))).1
      have hC := Complex.re_le_norm (Rectangle.horizontalEdge f_t H a 2)
      linarith
    linarith [hleft_bound H hH]
  have h1 : 16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss ≤ C_v := by
    dsimp [C_v]
    have : 0 ≤ 16 * (4 + C_ld + C_err) * Real.exp 2 := by positivity
    linarith
  have htail_nn : 0 ≤ T ^ 2 * K_F * Real.exp (-t / 2) := by positivity
  calc
    (Gaussian.vertical f_t).re
      ≤ 1 + (16 * (4 + C_ld + C_err) * Real.exp 2 * I_gauss) *
          (T ^ 2 * K_F * Real.exp (-t / 2)) := by
        linarith [hle_lim]
    _ ≤ 1 + C_v * (T ^ 2 * K_F * Real.exp (-t / 2)) := by
        linarith [mul_le_mul_of_nonneg_right h1 htail_nn]
    _ = 1 + C_v * T ^ 2 * K_F * Real.exp (-t / 2) := by ring

/-- Characterization `v ∈ ones F p ↔ v.asIdeal.absNorm = p.val` for `v : FinPlace F` and
`p : Nat.Primes`. -/
private lemma mem_ones_iff_absNorm_eq {F : Type*} [Field F] [NumberField F]
    (p : Nat.Primes) (v : FinPlace F) :
    v ∈ ones F p ↔ v.asIdeal.absNorm = p.val := by
  rw [ones, Finset.mem_filter, mem_pPlaces]
  constructor
  · rintro ⟨hp, hf1⟩
    rw [v.absNorm_eq, hp, hf1, pow_one]
  · intro habs
    rw [v.absNorm_eq] at habs
    have hq_prime : v.resPrime.val.Prime := v.resPrime.prop
    have hp_prime : p.val.Prime := p.prop
    have hdvd : v.resPrime.val ∣ p.val := by
      rw [← habs]
      exact dvd_pow_self _ v.f_pos.ne'
    have hqp : v.resPrime.val = p.val :=
      ((hp_prime.dvd_iff_eq hq_prime.ne_one).mp hdvd).symm
    refine ⟨hqp, ?_⟩
    rw [hqp] at habs
    have hpow1 : p.val ^ v.f = p.val ^ 1 := by simpa using habs
    exact Nat.pow_right_injective hp_prime.one_lt hpow1

/-- Invariance of `(ones F p).card` under a ring isomorphism `e : F ≃+* F₀`. -/
private lemma card_ones_eq_of_ringEquiv {F F₀ : Type*} [Field F] [NumberField F]
    [Field F₀] [NumberField F₀] (e : F ≃+* F₀) (p : Nat.Primes) :
    (ones F p).card = (ones F₀ p).card := by
  let E : HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 F₀) :=
    heightOneSpectrumEquivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  refine Finset.card_bij (fun (v : FinPlace F) _ => (E v : FinPlace F₀)) ?_ ?_ ?_
  · intro v hv
    rw [mem_ones_iff_absNorm_eq] at hv ⊢
    have habs : (E v).asIdeal.absNorm = v.asIdeal.absNorm :=
      absNorm_comap_symm_ringEquiv e v.asIdeal
    exact habs.trans hv
  · intro v₁ _ v₂ _ heq
    exact E.injective heq
  · intro w hw
    refine ⟨E.symm w, ?_, E.apply_symm_apply w⟩
    rw [mem_ones_iff_absNorm_eq] at hw ⊢
    have habs : (E (E.symm w)).asIdeal.absNorm = (E.symm w).asIdeal.absNorm :=
      absNorm_comap_symm_ringEquiv e (E.symm w).asIdeal
    rw [E.apply_symm_apply] at habs
    exact habs.symm.trans hw

private lemma exists_typeZero_ratAlgEquiv (F : Type*) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      Nonempty (@AlgEquiv ℚ F F₀ _ _ _ DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra) := by
  obtain ⟨F₀, hField₀, hNF₀, _hAlg₀, ⟨e_raw⟩⟩ := exists_typeZero_numberField_algEquiv F
  let _ : Field F₀ := hField₀
  let _ : NumberField F₀ := hNF₀
  obtain ⟨f⟩ : Nonempty (F ≃+* F₀) := ⟨e_raw.toRingEquiv⟩
  clear e_raw _hAlg₀
  exact ⟨F₀, hField₀, hNF₀,
    ⟨AlgEquiv.ofRingEquiv (f := f) (fun q => RingHom.map_rat_algebraMap f.toRingHom q)⟩⟩

/-- **Uniform ERH Degree-One Prime Log-Weighted Upper Bound**:
there exists an absolute constant `C > 0` such that for every algebraic number field `F` and every
`x ≥ 2`,
`∑_{p ≤ x} #(ones F p) * log p ≤ C * (x + √x * (log x)^2 * ([F : ℚ] + log |discr F|))`. -/
theorem degreeOne_prime_log_sum_le_of_erh :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [NumberField F] (x : ℝ), 2 ≤ x →
        (∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ) * Real.log p.val) ≤
          C * (x + Real.sqrt x * (Real.log x) ^ 2 *
            ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ))) := by
  obtain ⟨C_v, hC_v_ge1, hC_v⟩ := exists_shifted_gaussian_sum_bound
  let C_dens : ℝ := Real.exp 1 * Real.exp (1 / 2 : ℝ) * Real.sqrt (2 * π)
  have hC_dens_pos : 0 < C_dens := by dsimp [C_dens]; positivity
  let C_main : ℝ := C_dens * (3 + 5 * C_v) + Real.exp 8
  have hC_main_pos : 0 < C_main := by dsimp [C_main]; positivity
  refine ⟨C_main, hC_main_pos, ?_⟩
  intro F _ _ x hx_ge2
  -- Transfer `F : Type*` to `F₀ : Type` via `exists_typeZero_ratAlgEquiv`
  obtain ⟨F₀, hField₀, hNF₀, ⟨e⟩⟩ := exists_typeZero_ratAlgEquiv F
  let _ : Field F₀ := hField₀
  let _ : NumberField F₀ := hNF₀
  have hdeg_eq : Module.finrank ℚ F = Module.finrank ℚ F₀ :=
    LinearEquiv.finrank_eq e.toLinearEquiv
  have hdiscr_eq : NumberField.discr F = NumberField.discr F₀ :=
    NumberField.discr_eq_discr_of_algEquiv F e
  have hones_eq : ∀ p : Nat.Primes, (ones F p).card = (ones F₀ p).card :=
    card_ones_eq_of_ringEquiv e.toRingEquiv
  simp_rw [hones_eq, hdeg_eq, hdiscr_eq]
  clear hones_eq hdeg_eq hdiscr_eq e
  have hdeg_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₀))
  have hlog_discr_nn : 0 ≤ Real.log ((NumberField.discr F₀).natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F₀))
  let K_F : ℝ := (Module.finrank ℚ F₀ : ℝ) + Real.log ((NumberField.discr F₀).natAbs : ℝ)
  have hK_F_ge1 : 1 ≤ K_F := by dsimp [K_F]; linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hx_small : x < Real.exp 4
  · -- Bounded regime `2 ≤ x < exp 4`: `∑_{p ≤ x} #(ones F₀ p) * log p ≤ x * [F₀ : ℚ] * 4`
    have hsum_small :
        (∑ p ∈ primes ⌊x⌋₊, ((ones F₀ p).card : ℝ) * Real.log p.val) ≤
          (Real.exp 8) * (Real.sqrt x * (Real.log x) ^ 2 * K_F) := by
      have hcard_primes : ((primes ⌊x⌋₊).card : ℝ) ≤ x := by
        let embP : Nat.Primes ↪ ℕ := ⟨fun p => p.val, fun _ _ h => Subtype.ext h⟩
        have hsub : (primes ⌊x⌋₊).map embP ⊆ Finset.Icc 1 ⌊x⌋₊ := by
          intro n hn
          rcases Finset.mem_map.mp hn with ⟨p, hp, rfl⟩
          rw [Finset.mem_Icc]
          exact ⟨p.prop.pos, mem_primes.mp hp⟩
        have hle1 : (primes ⌊x⌋₊).card ≤ ⌊x⌋₊ := by
          simpa [Finset.card_map] using Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle1).trans (Nat.floor_le (by linarith))
      have hterm_le : ∀ p ∈ primes ⌊x⌋₊,
          ((ones F₀ p).card : ℝ) * Real.log p.val ≤ (Module.finrank ℚ F₀ : ℝ) * 4 := by
        intro p hp
        have : Fact p.val.Prime := ⟨p.prop⟩
        have h1 : ((ones F₀ p).card : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ) := by
          have hsub : ones F₀ p ⊆ pPlaces F₀ p.val := Finset.filter_subset _ _
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
            (by exact_mod_cast card_pPlaces_le F₀ p.val)
        have h2 : Real.log p.val ≤ 4 := by
          have hp_le_x : (p.val : ℝ) ≤ x :=
            (Nat.cast_le.mpr (mem_primes.mp hp)).trans (Nat.floor_le (by linarith))
          have hlt := (Real.log_le_log (by exact_mod_cast p.prop.pos) hp_le_x).trans_lt
            ((Real.log_lt_log (by linarith) hx_small).trans_eq (Real.log_exp 4))
          exact hlt.le
        exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
          (Nat.cast_nonneg _)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log x := by
        have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          rw [Real.le_log_iff_exp_le zero_lt_two]
          have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
        exact h2.trans (Real.log_le_log zero_lt_two hx_ge2)
      have hsqrt_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
      have hprod_ge : (1 / 4 : ℝ) * (Module.finrank ℚ F₀ : ℝ) ≤
          Real.sqrt x * (Real.log x) ^ 2 * K_F := by
        have hsq_ge : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
        have h1 : (1 / 4 : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
        have h2 : (Module.finrank ℚ F₀ : ℝ) ≤ K_F := by dsimp [K_F]; linarith
        nlinarith
      calc
        (∑ p ∈ primes ⌊x⌋₊, ((ones F₀ p).card : ℝ) * Real.log p.val)
          ≤ ∑ _p ∈ primes ⌊x⌋₊, ((Module.finrank ℚ F₀ : ℝ) * 4) := Finset.sum_le_sum hterm_le
        _ = ((primes ⌊x⌋₊).card : ℝ) * ((Module.finrank ℚ F₀ : ℝ) * 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp 4 * ((Module.finrank ℚ F₀ : ℝ) * 4) :=
            mul_le_mul_of_nonneg_right (hcard_primes.trans hx_small.le) (by positivity)
        _ ≤ Real.exp 8 * ((1 / 4 : ℝ) * (Module.finrank ℚ F₀ : ℝ)) := by
            have he4 : (16 : ℝ) ≤ Real.exp 4 := by
              have : 1 + (4 : ℝ) + 4 ^ 2 / 2 + 4 ^ 3 / 6 ≤ Real.exp 4 := by
                have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
                have hcalc : ∑ i ∈ Finset.range 4, (4 : ℝ) ^ i / (Nat.factorial i : ℝ) =
                    1 + 4 + 4 ^ 2 / 2 + 4 ^ 3 / 6 := by
                  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                    Nat.factorial]
                  ring
                linarith
              linarith
            have he8 : Real.exp 4 * Real.exp 4 = Real.exp 8 := by
              rw [← Real.exp_add]; norm_num
            calc
              Real.exp 4 * ((Module.finrank ℚ F₀ : ℝ) * 4)
                = Real.exp 4 * 16 * ((1 / 4 : ℝ) * (Module.finrank ℚ F₀ : ℝ)) := by ring
              _ ≤ Real.exp 4 * Real.exp 4 * ((1 / 4 : ℝ) * (Module.finrank ℚ F₀ : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left he4 (Real.exp_pos 4).le) (by positivity)
              _ = Real.exp 8 * ((1 / 4 : ℝ) * (Module.finrank ℚ F₀ : ℝ)) := by rw [he8]
        _ ≤ Real.exp 8 * (Real.sqrt x * (Real.log x) ^ 2 * K_F) :=
            mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos 8).le
    calc
      (∑ p ∈ primes ⌊x⌋₊, ((ones F₀ p).card : ℝ) * Real.log p.val)
        ≤ Real.exp 8 * (Real.sqrt x * (Real.log x) ^ 2 * K_F) := hsum_small
      _ ≤ C_main * (x + Real.sqrt x * (Real.log x) ^ 2 * K_F) := by
          have h1 : Real.exp 8 ≤ C_main := by
            dsimp [C_main]
            linarith [show 0 ≤ C_dens * (3 + 5 * C_v) by positivity]
          have h2 : Real.sqrt x * (Real.log x) ^ 2 * K_F ≤
              x + Real.sqrt x * (Real.log x) ^ 2 * K_F := by linarith
          exact mul_le_mul h1 h2 (by positivity) hC_main_pos.le
  · -- Main regime `x ≥ Real.exp 4`: sum unit-log intervals `k ∈ Finset.range (⌊Real.log x⌋₊ + 1)`
    push Not at hx_small
    let T : ℝ := Real.log x
    have hT_ge4 : 4 ≤ T := by
      have h := Real.log_le_log (Real.exp_pos 4) hx_small
      rwa [Real.log_exp] at h
    let N : ℕ := ⌊T⌋₊
    have hN_le : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
    let bucket (k : ℕ) : Finset Nat.Primes :=
      (primes ⌊x⌋₊).filter (fun p => ⌊Real.log p.val⌋₊ = k)
    -- Bound each bucket `k ∈ Finset.range (N + 1)` using `t = (k : ℝ)`
    have hbucket_le : ∀ k ∈ Finset.range (N + 1),
        (∑ p ∈ bucket k, ((ones F₀ p).card : ℝ) * Real.log p.val) ≤
          C_dens * (Real.exp (k : ℝ) + C_v * T ^ 2 * K_F * Real.exp ((k : ℝ) / 2)) := by
      intro k hk
      have hk_le_N : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_le_T : (k : ℝ) ≤ T := (Nat.cast_le.mpr hk_le_N).trans hN_le
      obtain ⟨hHasSum_k, hVert_k⟩ := hC_v F₀ hT_ge4 (Nat.cast_nonneg k) hk_le_T
      -- Finite partial sum over `bucket k` is at most the total nonnegative series
      have hfin_le :
          (∑ p ∈ bucket k,
            ((ones F₀ p).card : ℝ) * (Real.log p.val / p.val) *
              Gaussian.density 1 (Real.log p.val - (k : ℝ))) ≤
            1 + C_v * T ^ 2 * K_F * Real.exp (-(k : ℝ) / 2) := by
        refine (hHasSum_k.summable.sum_le_tsum (bucket k) fun p _ => ?_).trans
          (hHasSum_k.tsum_eq ▸ hVert_k)
        have : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
        exact mul_nonneg
          (mul_nonneg (Nat.cast_nonneg (ones F₀ p).card) (div_nonneg this (Nat.cast_nonneg p.val)))
          (by unfold Gaussian.density; positivity)
      -- Lower-bound `(1 / p) * density 1 (log p - k) ≥ C_dens⁻¹ * exp (-k)` on `bucket k`
      have hterm_lower : ∀ p ∈ bucket k,
          ((ones F₀ p).card : ℝ) * Real.log p.val ≤
            (C_dens * Real.exp (k : ℝ)) *
              (((ones F₀ p).card : ℝ) * (Real.log p.val / p.val) *
                Gaussian.density 1 (Real.log p.val - (k : ℝ))) := by
        intro p hp
        have hfl : ⌊Real.log p.val⌋₊ = k := (Finset.mem_filter.mp hp).2
        have hlogp_nn : 0 ≤ Real.log p.val :=
          Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
        have hk_lo : (k : ℝ) ≤ Real.log p.val := hfl ▸ Nat.floor_le hlogp_nn
        have hk_hi : Real.log p.val ≤ (k : ℝ) + 1 :=
          (hfl ▸ Nat.lt_floor_add_one (Real.log p.val)).le
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
        have hp_le_exp : (p.val : ℝ) ≤ Real.exp (k : ℝ) * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_log hp_pos, Real.exp_le_exp]
          exact hk_hi
        have hdiff_sq : (Real.log p.val - (k : ℝ)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ Real.log p.val - (k : ℝ) := by linarith
          have h1 : Real.log p.val - (k : ℝ) ≤ 1 := by linarith
          nlinarith
        have hdens_ge :
            (Real.exp (1 / 2 : ℝ) * Real.sqrt (2 * π))⁻¹ ≤
              Gaussian.density 1 (Real.log p.val - (k : ℝ)) := by
          unfold Gaussian.density
          rw [show 2 * π * (1 : ℝ) = 2 * π by ring,
            show 2 * (1 : ℝ) = 2 by ring, mul_inv, div_eq_mul_inv]
          have hexp_le :
              (Real.exp (1 / 2 : ℝ))⁻¹ ≤ Real.exp (-(Real.log p.val - (k : ℝ)) ^ 2 / 2) := by
            rw [← Real.exp_neg, Real.exp_le_exp]
            linarith
          exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg (2 * π)))
        have hker_prod :
            (1 : ℝ) ≤ (C_dens * Real.exp (k : ℝ)) *
              ((p.val : ℝ)⁻¹ * Gaussian.density 1 (Real.log p.val - (k : ℝ))) := by
          have hinv_p : (Real.exp (k : ℝ) * Real.exp 1)⁻¹ ≤ (p.val : ℝ)⁻¹ :=
            inv_anti₀ hp_pos hp_le_exp
          calc
            (1 : ℝ) = (C_dens * Real.exp (k : ℝ)) *
                ((Real.exp (k : ℝ) * Real.exp 1)⁻¹ *
                  (Real.exp (1 / 2 : ℝ) * Real.sqrt (2 * π))⁻¹) := by
                dsimp [C_dens]
                have h1 : Real.exp (k : ℝ) ≠ 0 := (Real.exp_pos _).ne'
                have h2 : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
                have h3 : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
                have h4 : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                field_simp [h1, h2, h3, h4]
            _ ≤ (C_dens * Real.exp (k : ℝ)) *
                ((p.val : ℝ)⁻¹ * Gaussian.density 1 (Real.log p.val - (k : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hinv_p hdens_ge (by positivity) (by positivity))
                  (by positivity)
        have hw_nn : 0 ≤ ((ones F₀ p).card : ℝ) * Real.log p.val :=
          mul_nonneg (Nat.cast_nonneg _) hlogp_nn
        calc
          ((ones F₀ p).card : ℝ) * Real.log p.val
            = (((ones F₀ p).card : ℝ) * Real.log p.val) * 1 := (mul_one _).symm
          _ ≤ (((ones F₀ p).card : ℝ) * Real.log p.val) *
                ((C_dens * Real.exp (k : ℝ)) *
                  ((p.val : ℝ)⁻¹ * Gaussian.density 1 (Real.log p.val - (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left hker_prod hw_nn
          _ = (C_dens * Real.exp (k : ℝ)) *
                (((ones F₀ p).card : ℝ) * (Real.log p.val / p.val) *
                  Gaussian.density 1 (Real.log p.val - (k : ℝ))) := by
              rw [div_eq_mul_inv]; ring
      calc
        (∑ p ∈ bucket k, ((ones F₀ p).card : ℝ) * Real.log p.val)
          ≤ ∑ p ∈ bucket k,
              (C_dens * Real.exp (k : ℝ)) *
                (((ones F₀ p).card : ℝ) * (Real.log p.val / p.val) *
                  Gaussian.density 1 (Real.log p.val - (k : ℝ))) :=
            Finset.sum_le_sum hterm_lower
        _ = (C_dens * Real.exp (k : ℝ)) *
              ∑ p ∈ bucket k,
                ((ones F₀ p).card : ℝ) * (Real.log p.val / p.val) *
                  Gaussian.density 1 (Real.log p.val - (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (C_dens * Real.exp (k : ℝ)) *
              (1 + C_v * T ^ 2 * K_F * Real.exp (-(k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfin_le (by positivity)
        _ = C_dens * (Real.exp (k : ℝ) + C_v * T ^ 2 * K_F * Real.exp ((k : ℝ) / 2)) := by
            have hexp_half : Real.exp (k : ℝ) * Real.exp (-(k : ℝ) / 2) =
                Real.exp ((k : ℝ) / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              (C_dens * Real.exp (k : ℝ)) *
                  (1 + C_v * T ^ 2 * K_F * Real.exp (-(k : ℝ) / 2))
                = C_dens * (Real.exp (k : ℝ) +
                    C_v * T ^ 2 * K_F * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ) / 2))) := by ring
              _ = C_dens * (Real.exp (k : ℝ) + C_v * T ^ 2 * K_F * Real.exp ((k : ℝ) / 2)) := by
                  rw [hexp_half]
    -- Partition `primes ⌊x⌋₊` into `Finset.biUnion (Finset.range (N + 1)) bucket`
    have hcover : (Finset.range (N + 1)).biUnion bucket = primes ⌊x⌋₊ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, bucket, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        refine ⟨⌊Real.log p.val⌋₊, ?_, hp, rfl⟩
        have hp_le_x : (p.val : ℝ) ≤ x :=
          (Nat.cast_le.mpr (mem_primes.mp hp)).trans (Nat.floor_le (by linarith))
        have hlog_le : Real.log p.val ≤ T :=
          Real.log_le_log (by exact_mod_cast p.prop.pos) hp_le_x
        exact Nat.lt_succ_of_le (Nat.floor_mono hlog_le)
    have hdisj :
        ((Finset.range (N + 1) : Set ℕ)).PairwiseDisjoint bucket := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    -- Geometric sum bounds `∑_{k ≤ N} exp k ≤ 3 * x` and `∑_{k ≤ N} exp (k / 2) ≤ 5 * √x`
    have hgeom_exp1 : (∑ k ∈ Finset.range (N + 1), Real.exp (k : ℝ)) ≤ 3 * x := by
      have heq_pow : ∀ k : ℕ, Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        intro k; rw [← Real.exp_nat_mul, mul_one]
      simp_rw [heq_pow]
      have he1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      rw [geom_sum_eq he1_gt1.ne']
      have he1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h3 := Real.sum_le_exp_of_nonneg zero_le_one 3
        have hcalc : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 5 / 2 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          norm_num
        linarith
      have hpow_N : (Real.exp 1) ^ (N + 1) = Real.exp (N : ℝ) * Real.exp 1 := by
        rw [pow_succ, ← Real.exp_nat_mul, mul_one]
      have hexpN_le : Real.exp (N : ℝ) ≤ x := by
        rw [← Real.exp_log (by linarith : 0 < x), Real.exp_le_exp]
        exact hN_le
      rw [div_le_iff₀ (by linarith)]
      rw [hpow_N]
      nlinarith [Real.exp_pos 1, Real.exp_pos (N : ℝ)]
    have hgeom_exphalf :
        (∑ k ∈ Finset.range (N + 1), Real.exp ((k : ℝ) / 2)) ≤ 5 * Real.sqrt x := by
      have heq_pow : ∀ k : ℕ, Real.exp ((k : ℝ) / 2) = (Real.exp (1 / 2 : ℝ)) ^ k := by
        intro k; rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [heq_pow]
      have hehalf_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have hehalf_gt1 : 1 < Real.exp (1 / 2 : ℝ) := by linarith
      rw [geom_sum_eq hehalf_gt1.ne']
      have hpow_N : (Real.exp (1 / 2 : ℝ)) ^ (N + 1) =
          Real.exp ((N : ℝ) / 2) * Real.exp (1 / 2 : ℝ) := by
        rw [pow_succ, ← Real.exp_nat_mul, mul_one_div]
      have hexpN2_le : Real.exp ((N : ℝ) / 2) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < x), Real.exp_le_exp]
        dsimp [T] at hN_le
        linarith
      have hehalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [div_le_iff₀ (by linarith)]
      rw [hpow_N]
      nlinarith [Real.exp_pos ((N : ℝ) / 2), Real.sqrt_nonneg x]
    rw [← hcover, Finset.sum_biUnion hdisj]
    calc
      (∑ k ∈ Finset.range (N + 1), ∑ p ∈ bucket k, ((ones F₀ p).card : ℝ) * Real.log p.val)
        ≤ ∑ k ∈ Finset.range (N + 1),
            C_dens * (Real.exp (k : ℝ) + C_v * T ^ 2 * K_F * Real.exp ((k : ℝ) / 2)) :=
          Finset.sum_le_sum hbucket_le
      _ = C_dens * ((∑ k ∈ Finset.range (N + 1), Real.exp (k : ℝ)) +
            C_v * T ^ 2 * K_F * (∑ k ∈ Finset.range (N + 1), Real.exp ((k : ℝ) / 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C_dens * (3 * x + C_v * T ^ 2 * K_F * (5 * Real.sqrt x)) := by
          gcongr
      _ = C_dens * (3 * x + (5 * C_v) * (Real.sqrt x * T ^ 2 * K_F)) := by ring
      _ ≤ C_dens * ((3 + 5 * C_v) * (x + Real.sqrt x * T ^ 2 * K_F)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_dens_pos.le
          have hx_nn : 0 ≤ x := by linarith
          have hrest_nn : 0 ≤ Real.sqrt x * T ^ 2 * K_F := by positivity
          nlinarith [hC_v_ge1]
      _ = (C_dens * (3 + 5 * C_v)) * (x + Real.sqrt x * T ^ 2 * K_F) := by ring
      _ ≤ C_main * (x + Real.sqrt x * (Real.log x) ^ 2 * K_F) := by
          have hle : C_dens * (3 + 5 * C_v) ≤ C_main := by
            dsimp [C_main]
            linarith [Real.exp_pos 8]
          exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Uniform ERH Degree-One Prime Count Upper Bound**:
there exists an absolute constant `C > 0` such that for every algebraic number field `F` and every
`x ≥ 2`,
`∑_{p ≤ x} #(ones F p) ≤ C * (x / log x + √x * log x * ([F : ℚ] + log |discr F|))`. -/
theorem degreeOne_primes_count_le_of_erh :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [NumberField F] (x : ℝ), 2 ≤ x →
        (∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ)) ≤
          C * (x / Real.log x + Real.sqrt x * Real.log x *
            ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := degreeOne_prime_log_sum_le_of_erh
  refine ⟨2 * C₀ + 4, by positivity, ?_⟩
  intro F _ _ x hx_ge2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log x := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le zero_lt_two]
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    exact h2.trans (Real.log_le_log zero_lt_two hx_ge2)
  let S_lo : Finset Nat.Primes := (primes ⌊x⌋₊).filter (fun p => (p.val : ℝ) ≤ Real.sqrt x)
  let S_hi : Finset Nat.Primes := (primes ⌊x⌋₊).filter (fun p => ¬((p.val : ℝ) ≤ Real.sqrt x))
  have hsplit :
      (∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ)) =
        (∑ p ∈ S_lo, ((ones F p).card : ℝ)) + (∑ p ∈ S_hi, ((ones F p).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (primes ⌊x⌋₊)
      (fun p => (p.val : ℝ) ≤ Real.sqrt x) _).symm
  -- Bound `S_lo`: at most `√x` primes, each with `#(ones F p) ≤ [F : ℚ]`
  have hlo_le :
      (∑ p ∈ S_lo, ((ones F p).card : ℝ)) ≤
        2 * (Real.sqrt x * Real.log x *
          ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ))) := by
    have hcard_lo : (S_lo.card : ℝ) ≤ Real.sqrt x := by
      let embP : Nat.Primes ↪ ℕ := ⟨fun p => p.val, fun _ _ h => Subtype.ext h⟩
      have hsub : S_lo.map embP ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
        intro n hn
        rcases Finset.mem_map.mp hn with ⟨p, hp, rfl⟩
        rw [Finset.mem_Icc]
        exact ⟨p.prop.pos, Nat.le_floor (Finset.mem_filter.mp hp).2⟩
      have hle : S_lo.card ≤ ⌊Real.sqrt x⌋₊ := by
        simpa [Finset.card_map] using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hones_le : ∀ p ∈ S_lo, ((ones F p).card : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      intro p _
      have : Fact p.val.Prime := ⟨p.prop⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (by exact_mod_cast card_pPlaces_le F p.val)
    have hlog_discr_nn : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    calc
      (∑ p ∈ S_lo, ((ones F p).card : ℝ))
        ≤ ∑ _p ∈ S_lo, (Module.finrank ℚ F : ℝ) := Finset.sum_le_sum hones_le
      _ = (S_lo.card : ℝ) * (Module.finrank ℚ F : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt x * (Module.finrank ℚ F : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_lo (Nat.cast_nonneg _)
      _ = Real.sqrt x * 1 * (Module.finrank ℚ F : ℝ) := by ring
      _ ≤ Real.sqrt x * (2 * Real.log x) *
            ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ)) := by
          have h1 : 1 ≤ 2 * Real.log x := by linarith
          have h2 : (Module.finrank ℚ F : ℝ) ≤
              (Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ) :=
            le_add_of_nonneg_right hlog_discr_nn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x))
            h2 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (Real.sqrt x * Real.log x *
            ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ))) := by ring
  -- Bound `S_hi`: `log p > (1 / 2) * log x`
  have hhi_le :
      (∑ p ∈ S_hi, ((ones F p).card : ℝ)) ≤
        (2 * C₀) * (x / Real.log x + Real.sqrt x * Real.log x *
          ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ))) := by
    have hterm_hi : ∀ p ∈ S_hi,
        ((ones F p).card : ℝ) * ((1 / 2 : ℝ) * Real.log x) ≤
          ((ones F p).card : ℝ) * Real.log p.val := by
      intro p hp
      have hgt : Real.sqrt x < (p.val : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hlog_gt : Real.log (Real.sqrt x) ≤ Real.log p.val :=
        Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hgt.le
      rw [Real.log_sqrt (by linarith)] at hlog_gt
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hsum_hi_log :
        (∑ p ∈ S_hi, ((ones F p).card : ℝ)) * ((1 / 2 : ℝ) * Real.log x) ≤
          ∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ) * Real.log p.val := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum hterm_hi).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)))
    have hmain := hsum_hi_log.trans (hC₀ F x hx_ge2)
    rw [← le_div_iff₀ (by positivity : 0 < (1 / 2 : ℝ) * Real.log x)] at hmain
    refine hmain.trans (le_of_eq ?_)
    have hne : Real.log x ≠ 0 := hlogx_pos.ne'
    field_simp [hne]
  rw [hsplit]
  have hx_div_nn : 0 ≤ x / Real.log x := div_nonneg (by linarith) hlogx_pos.le
  have hK_nn : 0 ≤ Real.sqrt x * Real.log x *
      ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ)) := by
    have : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    positivity
  linarith

/-- **Uniform ERH Completely-Split Prime Count Upper Bound** (standalone theorem with explicit
`[F : ℚ]` and `log |(NumberField.discr F).natAbs|` dependence):
there exists an absolute constant `C > 0` such that for every algebraic number field `F` and every
`x ≥ 2`, the number of rational primes `p ≤ x` having `[F : ℚ]` distinct degree-one prime ideals
above `p` in `F` is at most
`C * (x / ([F : ℚ] * log x) + √x * log x * (1 + log |discr F| / [F : ℚ]))`. -/
theorem completelySplit_primes_count_le_of_erh :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [NumberField F] (x : ℝ), 2 ≤ x →
        (((primes ⌊x⌋₊).filter (fun p => (ones F p).card = Module.finrank ℚ F)).card : ℝ) ≤
          C * (x / ((Module.finrank ℚ F : ℝ) * Real.log x) +
            Real.sqrt x * Real.log x *
              (1 + Real.log ((NumberField.discr F).natAbs : ℝ) / (Module.finrank ℚ F : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := degreeOne_primes_count_le_of_erh
  refine ⟨C, hC_pos, ?_⟩
  intro F _ _ x hx_ge2
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  let S_split := (primes ⌊x⌋₊).filter (fun p => (ones F p).card = Module.finrank ℚ F)
  have hmul_le :
      (S_split.card : ℝ) * (Module.finrank ℚ F : ℝ) ≤
        ∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ) := by
    have heq : (S_split.card : ℝ) * (Module.finrank ℚ F : ℝ) =
        ∑ p ∈ S_split, ((ones F p).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact_mod_cast ((Finset.mem_filter.mp hp).2).symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have hbound := (le_div_iff₀ hdeg_pos).mpr (hmul_le.trans (hC F x hx_ge2))
  refine hbound.trans (le_of_eq ?_)
  have hdeg_ne : (Module.finrank ℚ F : ℝ) ≠ 0 := hdeg_pos.ne'
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hdeg_ne, hlog_ne]

end TruthMines.EuclideanNumberFields
end
