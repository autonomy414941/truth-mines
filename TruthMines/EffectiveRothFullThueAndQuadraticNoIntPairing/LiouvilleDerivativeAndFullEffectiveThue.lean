import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Unconditional Liouville Complex-Root Separation and Full Effective Thue Bounds

This module advances the Diophantine frontier around Alpöge's explicit effective Roth statement
(`EffectiveRoth.lean`):

1. **Exact Alpöge formulation**: We formalize `rothExplicitThreshold` and
   `rpow_lt_abs_sub_of_rothExplicitThreshold` (`EffectiveRothStatement`) verbatim, together with
   the homogenised Thue binary form `thueBinaryForm f x y = y^d f(x/y)` and the coefficient
   `ℓ¹`-height `polyOneNorm f = ∑_{i ∈ f.support} |f.coeff i|`.
2. **Unconditional Cauchy bound, complete complex linear factorization, and Liouville derivative /
   root-separation lower bounds**: Purely from `f : Polynomial ℤ` with `2 ≤ f.natDegree` and
   `Irreducible (f.map (Int.castRingHom ℚ))` — with zero externally supplied factorization or
   separation constants — we prove:
   - `complex_root_norm_le_one_add_polyOneNorm`: `‖ζ‖ ≤ 1 + polyOneNorm f` for every complex root
     `ζ ∈ ℂ` of `f`.
   - `exists_complex_linear_factorization`: `f.map (Int.castRingHom ℂ)` splits completely as
     `C (f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, (X - C (α i))`.
   - `liouville_complex_root_deriv_lower_bound`: via algebraic integrality of
     `(f.leadingCoeff)^(d - 1) * f'(θ)` in `AdjoinRoot (f.map (Int.castRingHom ℚ))` and the field
     norm product over complex embeddings (`Algebra.norm_eq_prod_embeddings`), every complex root
     `ζ ∈ ℂ` of `f` satisfies the explicit strictly positive lower bound
     `0 < liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖`.
   - `liouville_complex_root_separation`: every complex linear factorization of `f` has pairwise
     distinct roots (`Function.Injective α`) separated by at least
     `0 < liouvilleRootSeparation f ≤ ‖α i - α j‖` for all `i ≠ j`.
3. **Hypothesis-free full-coordinate `(x, y)` effective Thue theorem from `EffectiveRothStatement`
   alone**: Using nearest-root selection over `ℂ`, complex-conjugate root separation for non-real
   nearest roots (`2 |Im(α_k)| = ‖α_k - conj(α_k)‖ ≥ liouvilleRootSeparation f`), `EffectiveRothStatement`
   at `n = 1` (exponent `-5/2`) for real nearest roots, and unconditional Cauchy archimedean control
   of `|x|` in terms of `|y|` and `m`, we prove `effectiveRoth_implies_full_thue_coordinate_bound`
   and `effectiveRoth_implies_finite_thue_solutions` for **all** `(x, y) ∈ ℤ × ℤ` assuming **only**
   `EffectiveRothStatement`, `3 ≤ f.natDegree`, and `Irreducible (f.map (Int.castRingHom ℚ))`.
-/

namespace TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing

open scoped BigOperators
open Polynomial

/-- Explicit double-exponential threshold `2^(2^64 * (n+1)^6 * (⌊log₂(e*(n+1))⌋ + 2)^5)` from
Alpöge's `EffectiveRoth.lean`. -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Coefficient `ℓ¹`-norm `H(f) = ∑_{i ∈ f.support} |f_i|` of an integer polynomial `f ∈ ℤ[X]`. -/
def polyOneNorm (f : Polynomial ℤ) : ℝ :=
  ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Exact effective Roth conjecture (`EffectiveRoth.lean`): for every `n : ℕ`, every `ℚ`-irreducible
integer polynomial `f` of degree `e = f.natDegree ≥ 2`, every real root `α` of `f`, and every
rational `x / y` (`y > 0`) with `log y ≥ rothExplicitThreshold e n * (1 + log H(f))`,
`|α - x / y| > y^(-2 - 1/(n+1))`. -/
def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ) (_hf : 2 ≤ f.natDegree)
    (_hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (_hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (_hy : 0 < y)
    (_hC : (rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ)),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|

/-- Canonical alias for the exact effective Roth statement. -/
abbrev EffectiveRothStatement : Prop :=
  rpow_lt_abs_sub_of_rothExplicitThreshold

/-- Homogenised binary form `F_f(x, y) = ∑_{i=0}^d f_i x^i y^{d-i}` associated to `f ∈ ℤ[X]`
of degree `d = f.natDegree`. -/
def thueBinaryForm (f : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i * y ^ (f.natDegree - i)

/-- Explicit Liouville lower bound on `‖f'(ζ)‖` at any complex root `ζ ∈ ℂ` of a `ℚ`-irreducible
integer polynomial `f` of degree `d ≥ 2`. -/
noncomputable def liouvilleDerivLowerBound (f : Polynomial ℤ) : ℝ :=
  1 / (|(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
    ((f.natDegree : ℝ) * polyOneNorm f * (1 + polyOneNorm f) ^ (f.natDegree - 1)) ^
      (f.natDegree - 1))

/-- Explicit pairwise separation lower bound `δ(f) > 0` between distinct complex roots of a
`ℚ`-irreducible integer polynomial `f` of degree `d ≥ 2`. -/
noncomputable def liouvilleRootSeparation (f : Polynomial ℤ) : ℝ :=
  liouvilleDerivLowerBound f /
    (|(f.leadingCoeff : ℝ)| * (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2))

/-- Explicit upper bound on `|y|` for all integer solutions `(x, y) ∈ ℤ × ℤ` to
`|thueBinaryForm f x y| ≤ m` under `EffectiveRothStatement` (`n = 1`, exponent `-5/2`). -/
noncomputable def explicitThueYBound (f : Polynomial ℤ) (m : ℕ) : ℝ :=
  max (Real.exp ((rothExplicitThreshold f.natDegree 1 : ℝ) * (1 + Real.log (polyOneNorm f))))
    (max (((m : ℝ) / (|(f.leadingCoeff : ℝ)| *
        (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1))) ^ 2)
      ((m : ℝ) / (|(f.leadingCoeff : ℝ)| *
        (liouvilleRootSeparation f / 2) ^ f.natDegree)))

/-- Explicit full-coordinate upper bound on `max |x| |y|` for all integer solutions
`(x, y) ∈ ℤ × ℤ` to `|thueBinaryForm f x y| ≤ m`, expressed purely in terms of `f` and `m`. -/
noncomputable def explicitFullThueCoordBound (f : Polynomial ℤ) (m : ℕ) : ℝ :=
  (1 + polyOneNorm f) * explicitThueYBound f m + (m : ℝ) + 1

/-! ## Basic Height & Cauchy Complex Root Bounds -/

lemma polyOneNorm_eq_sum_range (f : Polynomial ℤ) :
    polyOneNorm f = ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
  unfold polyOneNorm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)))
  · intro i _ hi
    have h0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [h0]

lemma one_le_abs_leadingCoeff_of_pos_natDegree {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) :
    (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf
    omega
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc_ne
  exact_mod_cast h1

lemma one_le_polyOneNorm_of_pos_natDegree {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) :
    (1 : ℝ) ≤ polyOneNorm f := by
  rw [polyOneNorm_eq_sum_range, Finset.sum_range_succ]
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlc : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    simpa [Polynomial.coeff_natDegree] using one_le_abs_leadingCoeff_of_pos_natDegree hf
  linarith

/-- **Cauchy's complex root bound**: every complex root `ζ ∈ ℂ` of `f ∈ ℤ[X]` (`1 ≤ f.natDegree`)
satisfies `‖ζ‖ ≤ 1 + polyOneNorm f`. -/
theorem complex_root_norm_le_one_add_polyOneNorm {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree)
    {ζ : ℂ} (hζ : Polynomial.aeval ζ f = 0) :
    ‖ζ‖ ≤ 1 + polyOneNorm f := by
  have hH_pos : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf
  by_cases hle : ‖ζ‖ ≤ 1
  · linarith
  · push Not at hle
    have hd_eval : (∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * ζ ^ i) +
        (f.leadingCoeff : ℂ) * ζ ^ f.natDegree = 0 := by
      have ha : Polynomial.aeval ζ f =
          ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℂ) * ζ ^ i := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Algebra.smul_def]
      rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at ha
      simpa [ha] using hζ
    have hlead_eq : (f.leadingCoeff : ℂ) * ζ ^ f.natDegree =
        - ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * ζ ^ i :=
      eq_neg_of_add_eq_zero_right hd_eval
    have hnorm_eq : |(f.leadingCoeff : ℝ)| * ‖ζ‖ ^ f.natDegree ≤
        ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖ζ‖ ^ i := by
      have h1 : ‖(f.leadingCoeff : ℂ) * ζ ^ f.natDegree‖ =
          |(f.leadingCoeff : ℝ)| * ‖ζ‖ ^ f.natDegree := by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
      rw [← h1, hlead_eq, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_intCast]
    have hpow_bound : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖ζ‖ ^ i ≤
        polyOneNorm f * ‖ζ‖ ^ (f.natDegree - 1) := by
      calc
        ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖ζ‖ ^ i
            ≤ ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * ‖ζ‖ ^ (f.natDegree - 1) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hi_le : i ≤ f.natDegree - 1 :=
                Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hle.le hi_le) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)|) * ‖ζ‖ ^ (f.natDegree - 1) := by
              rw [← Finset.sum_mul]
        _ ≤ polyOneNorm f * ‖ζ‖ ^ (f.natDegree - 1) := by
              have hsub : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| ≤ polyOneNorm f := by
                rw [polyOneNorm_eq_sum_range, Finset.sum_range_succ]
                linarith [abs_nonneg (f.coeff f.natDegree : ℝ)]
              exact mul_le_mul_of_nonneg_right hsub (pow_nonneg (by positivity) _)
    have hlc1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf
    have hpow_pos : (0 : ℝ) < ‖ζ‖ ^ (f.natDegree - 1) := pow_pos (by linarith) _
    have hpow_split : ‖ζ‖ * ‖ζ‖ ^ (f.natDegree - 1) = ‖ζ‖ ^ f.natDegree := by
      rw [← pow_succ', Nat.sub_add_cancel hf]
    have hmul : ‖ζ‖ * ‖ζ‖ ^ (f.natDegree - 1) ≤ polyOneNorm f * ‖ζ‖ ^ (f.natDegree - 1) := by
      calc
        ‖ζ‖ * ‖ζ‖ ^ (f.natDegree - 1) = 1 * ‖ζ‖ ^ f.natDegree := by rw [one_mul, hpow_split]
        _ ≤ |(f.leadingCoeff : ℝ)| * ‖ζ‖ ^ f.natDegree :=
            mul_le_mul_of_nonneg_right hlc1 (pow_nonneg (by positivity) _)
        _ ≤ polyOneNorm f * ‖ζ‖ ^ (f.natDegree - 1) := hnorm_eq.trans hpow_bound
    have hζ_le : ‖ζ‖ ≤ polyOneNorm f := le_of_mul_le_mul_right hmul hpow_pos
    linarith

lemma aeval_derivative_eq_sum_range (f : Polynomial ℤ) {A : Type*} [CommRing A] [Algebra ℤ A]
    (x : A) :
    Polynomial.aeval x f.derivative =
      ∑ j ∈ Finset.range f.natDegree,
        (algebraMap ℤ A (f.coeff (j + 1) * ((j : ℤ) + 1))) * x ^ j := by
  have hf_sum : f = ∑ i ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow f
  conv_lhs => rw [hf_sum]
  rw [map_sum, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Polynomial.derivative_C, map_zero, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.derivative_C_mul_X_pow]
  simp [map_mul, map_pow, Nat.cast_add, Nat.cast_one, mul_assoc]

lemma complex_deriv_norm_upper_bound {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 + polyOneNorm f) :
    ‖Polynomial.aeval ζ f.derivative‖ ≤
      (f.natDegree : ℝ) * polyOneNorm f * (1 + polyOneNorm f) ^ (f.natDegree - 1) := by
  have hH1 : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf
  have hR1 : (1 : ℝ) ≤ 1 + polyOneNorm f := by linarith
  rw [aeval_derivative_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.range f.natDegree,
        ‖(algebraMap ℤ ℂ (f.coeff (j + 1) * ((j : ℤ) + 1))) * ζ ^ j‖
        ≤ ∑ j ∈ Finset.range f.natDegree,
            |(f.coeff (j + 1) : ℝ)| * ((f.natDegree : ℝ) *
              (1 + polyOneNorm f) ^ (f.natDegree - 1)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : j < f.natDegree := Finset.mem_range.mp hj
          have hj_le : j ≤ f.natDegree - 1 := Nat.le_sub_one_of_lt hj_lt
          have hj1_le : ((j : ℝ) + 1) ≤ (f.natDegree : ℝ) := by exact_mod_cast hj_lt
          have hpow : ‖ζ‖ ^ j ≤ (1 + polyOneNorm f) ^ (f.natDegree - 1) :=
            (pow_le_pow_left₀ (norm_nonneg _) hζ j).trans (pow_le_pow_right₀ hR1 hj_le)
          rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
          push_cast
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul hj1_le hpow (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range f.natDegree, |(f.coeff (j + 1) : ℝ)|) *
          ((f.natDegree : ℝ) * (1 + polyOneNorm f) ^ (f.natDegree - 1)) := by
          rw [← Finset.sum_mul]
    _ ≤ polyOneNorm f * ((f.natDegree : ℝ) * (1 + polyOneNorm f) ^ (f.natDegree - 1)) := by
          have hsub : ∑ j ∈ Finset.range f.natDegree, |(f.coeff (j + 1) : ℝ)| ≤ polyOneNorm f := by
            rw [polyOneNorm_eq_sum_range, Finset.sum_range_succ']
            linarith [abs_nonneg (f.coeff 0 : ℝ)]
          exact mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = (f.natDegree : ℝ) * polyOneNorm f * (1 + polyOneNorm f) ^ (f.natDegree - 1) := by ring

/-! ## Unconditional Liouville Complex-Root Derivative & Separation Lower Bounds -/

private lemma finset_prod_nonneg_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (h0 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hafg : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_fg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      finset_prod_nonneg_real s f (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hafg hs_fg hs0 (le_trans ha0 hafg)

private lemma isIntegral_adjoin_deriv {L : Type*} [CommRing L] {f : Polynomial ℤ}
    (hf1 : 1 ≤ f.natDegree) {θ : L} (hθ_f : Polynomial.aeval θ f = 0) :
    IsIntegral ℤ
      ((algebraMap ℤ L f.leadingCoeff) ^ (f.natDegree - 1) *
        Polynomial.aeval θ f.derivative) := by
  let a : ℤ := f.leadingCoeff
  let η : L := (algebraMap ℤ L a) * θ
  have hη_int : IsIntegral ℤ η := by
    let d := f.natDegree
    let P : Polynomial ℤ :=
      Polynomial.X ^ d +
        ∑ i ∈ Finset.range d,
          Polynomial.C (f.coeff i * a ^ (d - 1 - i)) * Polynomial.X ^ i
    refine ⟨P, ?_, ?_⟩
    · apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d)
      rw [Polynomial.degree_X_pow]
      apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (d : WithBot ℕ))]
      intro i hi
      have hi_lt : i < d := Finset.mem_range.mp hi
      exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (by exact_mod_cast hi_lt)
    · rw [← Polynomial.aeval_def]
      dsimp [P]
      rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
      have hrewrite :
          (η ^ d + ∑ i ∈ Finset.range d,
            (Polynomial.aeval η) (Polynomial.C (f.coeff i * a ^ (d - 1 - i)) * Polynomial.X ^ i)) =
          (algebraMap ℤ L a) ^ (d - 1) * Polynomial.aeval θ f := by
        have haeval : Polynomial.aeval θ f =
            (∑ i ∈ Finset.range d, (algebraMap ℤ L (f.coeff i)) * θ ^ i) +
              (algebraMap ℤ L a) * θ ^ d := by
          have hsum : Polynomial.aeval θ f =
              ∑ i ∈ Finset.range (d + 1), (algebraMap ℤ L (f.coeff i)) * θ ^ i := by
            rw [Polynomial.aeval_eq_sum_range]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [Algebra.smul_def]
          rw [Finset.sum_range_succ] at hsum
          simpa [a, d, Polynomial.coeff_natDegree] using hsum
        rw [haeval, mul_add, Finset.mul_sum, add_comm]
        congr 1
        · refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
          dsimp [η]
          rw [mul_pow]
          have hexp : (algebraMap ℤ L a) ^ (d - 1 - i) * (algebraMap ℤ L a) ^ i =
              (algebraMap ℤ L a) ^ (d - 1) := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
          calc
            (algebraMap ℤ L (f.coeff i)) * (algebraMap ℤ L a) ^ (d - 1 - i) *
                ((algebraMap ℤ L a) ^ i * θ ^ i)
                = (algebraMap ℤ L (f.coeff i)) *
                    ((algebraMap ℤ L a) ^ (d - 1 - i) * (algebraMap ℤ L a) ^ i) * θ ^ i := by ring
            _ = (algebraMap ℤ L a) ^ (d - 1) * ((algebraMap ℤ L (f.coeff i)) * θ ^ i) := by
              rw [hexp]
              ring
        · change ((algebraMap ℤ L a) * θ) ^ d = _
          rw [mul_pow]
          have hd_split : (algebraMap ℤ L a) ^ d =
              (algebraMap ℤ L a) ^ (d - 1) * (algebraMap ℤ L a) := by
            have hd1 : 1 ≤ d := hf1
            conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
          rw [hd_split]
          ring
      rw [hrewrite, hθ_f, mul_zero]
  have hξ_eq :
      (algebraMap ℤ L a) ^ (f.natDegree - 1) * Polynomial.aeval θ f.derivative =
        ∑ j ∈ Finset.range f.natDegree,
          (algebraMap ℤ L
            (f.coeff (j + 1) * ((j : ℤ) + 1) * a ^ (f.natDegree - 1 - j))) * η ^ j := by
    rw [aeval_derivative_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_le : j ≤ f.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow]
    dsimp [η]
    rw [mul_pow]
    have hexp : (algebraMap ℤ L a) ^ (f.natDegree - 1 - j) * (algebraMap ℤ L a) ^ j =
        (algebraMap ℤ L a) ^ (f.natDegree - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    calc
      (algebraMap ℤ L a) ^ (f.natDegree - 1) *
          ((algebraMap ℤ L (f.coeff (j + 1)) * algebraMap ℤ L ((j : ℤ) + 1)) * θ ^ j)
          = (algebraMap ℤ L (f.coeff (j + 1)) * algebraMap ℤ L ((j : ℤ) + 1)) *
              ((algebraMap ℤ L a) ^ (f.natDegree - 1 - j) * (algebraMap ℤ L a) ^ j) * θ ^ j := by
            rw [hexp]
            ring
      _ = ((algebraMap ℤ L (f.coeff (j + 1)) * algebraMap ℤ L ((j : ℤ) + 1)) *
            (algebraMap ℤ L a) ^ (f.natDegree - 1 - j)) *
            ((algebraMap ℤ L a) ^ j * θ ^ j) := by ring
  change (algebraMap ℤ L f.leadingCoeff) ^ (f.natDegree - 1) *
      Polynomial.aeval θ f.derivative =
    ∑ j ∈ Finset.range f.natDegree,
      (algebraMap ℤ L
        (f.coeff (j + 1) * ((j : ℤ) + 1) * f.leadingCoeff ^ (f.natDegree - 1 - j))) * η ^ j at hξ_eq
  rw [hξ_eq]
  refine IsIntegral.sum _ (fun j _ => ?_)
  exact isIntegral_algebraMap.mul (hη_int.pow j)

private lemma norm_prod_embeddings_ge_one {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {ξ : L} (hξ_ne : ξ ≠ 0) (hξ_int : IsIntegral ℤ ξ) :
    (1 : ℝ) ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ξ‖ := by
  have : IsScalarTower ℤ ℚ L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hnorm_ne : Algebra.norm ℚ ξ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hξ_ne
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ ξ) := Algebra.isIntegral_norm ℚ hξ_int
  obtain ⟨N, hN⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hnorm_int
  have hN_ne : N ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hN, h0, map_zero]
  have hnorm_ge_one : (1 : ℝ) ≤ ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ ξ)‖ := by
    rw [← hN]
    have hcast : (algebraMap ℚ ℂ) ((algebraMap ℤ ℚ) N) = (N : ℂ) := by simp
    rw [hcast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hN_ne
  have hprod_eq : ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ ξ)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ξ‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ ξ, norm_prod]
  rwa [← hprod_eq]

private lemma liouville_deriv_bound_in_field {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {f : Polynomial ℤ} (hf1 : 1 ≤ f.natDegree)
    (hfinrank : Module.finrank ℚ L = f.natDegree)
    {θ : L} (hθ_f : Polynomial.aeval θ f = 0)
    (hderiv_ne : Polynomial.aeval θ f.derivative ≠ 0)
    {ζ : ℂ} (σ₀ : L →ₐ[ℚ] ℂ) (hσ₀_θ : σ₀ θ = ζ) :
    liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖ := by
  classical
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf1
    omega
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let ξ : L := (algebraMap ℤ L f.leadingCoeff) ^ (f.natDegree - 1) *
    Polynomial.aeval θ f.derivative
  have ha_ne : (algebraMap ℤ L f.leadingCoeff) ≠ 0 := by
    have hq : (f.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hlc_ne
    have hmap : algebraMap ℤ L f.leadingCoeff = algebraMap ℚ L (f.leadingCoeff : ℚ) := by simp
    rw [hmap]
    exact (map_ne_zero_iff (algebraMap ℚ L) (RingHom.injective (algebraMap ℚ L))).mpr hq
  have hξ_ne : ξ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha_ne) hderiv_ne
  have hξ_int : IsIntegral ℤ ξ := isIntegral_adjoin_deriv hf1 hθ_f
  have hprod_ge_one : (1 : ℝ) ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ξ‖ :=
    norm_prod_embeddings_ge_one hξ_ne hξ_int
  have hcard : Fintype.card (L →ₐ[ℚ] ℂ) = f.natDegree := by
    rw [AlgHom.card ℚ L ℂ, hfinrank]
  let M : ℝ := (f.natDegree : ℝ) * polyOneNorm f * (1 + polyOneNorm f) ^ (f.natDegree - 1)
  have hσ_factor : ∀ σ : L →ₐ[ℚ] ℂ,
      ‖σ ξ‖ = |(f.leadingCoeff : ℝ)| ^ (f.natDegree - 1) *
        ‖Polynomial.aeval (σ θ) f.derivative‖ := by
    intro σ
    have hξ_def : ξ = (algebraMap ℤ L f.leadingCoeff) ^ (f.natDegree - 1) *
        Polynomial.aeval θ f.derivative := rfl
    have hmap1 : σ (algebraMap ℤ L f.leadingCoeff) = (f.leadingCoeff : ℂ) := by simp
    have hmap2 : σ (Polynomial.aeval θ f.derivative) = Polynomial.aeval (σ θ) f.derivative := by
      rw [aeval_derivative_eq_sum_range, aeval_derivative_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp
    rw [hξ_def, map_mul, map_pow, hmap1, hmap2, norm_mul, norm_pow, Complex.norm_intCast]
  have hσ_bound : ∀ σ : L →ₐ[ℚ] ℂ, ‖Polynomial.aeval (σ θ) f.derivative‖ ≤ M := by
    intro σ
    have hroot_σ : Polynomial.aeval (σ θ) f = 0 := by
      have h1 : σ (Polynomial.aeval θ f) = Polynomial.aeval (σ θ) f := by
        rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Algebra.smul_def]
      rw [← h1, hθ_f, map_zero]
    exact complex_deriv_norm_upper_bound hf1 (complex_root_norm_le_one_add_polyOneNorm hf1 hroot_σ)
  have hprod_bound :
      ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ξ‖ ≤
        (|(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
          M ^ (f.natDegree - 1)) * ‖Polynomial.aeval ζ f.derivative‖ := by
    have hsplit_const :
        ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ξ‖ =
          (|(f.leadingCoeff : ℝ)| ^ (f.natDegree - 1)) ^ f.natDegree *
            ∏ σ : L →ₐ[ℚ] ℂ, ‖Polynomial.aeval (σ θ) f.derivative‖ := by
      simp_rw [hσ_factor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
    rw [hsplit_const, ← pow_mul, Nat.mul_comm (f.natDegree - 1) f.natDegree]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀), hσ₀_θ]
    have herase_card : (Finset.univ.erase σ₀).card = f.natDegree - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, hcard]
    have herase_le :
        ∏ σ ∈ Finset.univ.erase σ₀, ‖Polynomial.aeval (σ θ) f.derivative‖ ≤
          M ^ (f.natDegree - 1) := by
      calc
        ∏ σ ∈ Finset.univ.erase σ₀, ‖Polynomial.aeval (σ θ) f.derivative‖
            ≤ ∏ _σ ∈ Finset.univ.erase σ₀, M :=
              finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _) (fun σ _ => hσ_bound σ)
        _ = M ^ (f.natDegree - 1) := by rw [Finset.prod_const, herase_card]
    calc
      |(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
          (‖Polynomial.aeval ζ f.derivative‖ *
            ∏ σ ∈ Finset.univ.erase σ₀, ‖Polynomial.aeval (σ θ) f.derivative‖)
          ≤ |(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
              (‖Polynomial.aeval ζ f.derivative‖ * M ^ (f.natDegree - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left herase_le (norm_nonneg _)
      _ = (|(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
            M ^ (f.natDegree - 1)) * ‖Polynomial.aeval ζ f.derivative‖ := by ring
  have h1 : (1 : ℝ) ≤ (|(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
      M ^ (f.natDegree - 1)) * ‖Polynomial.aeval ζ f.derivative‖ :=
    le_trans hprod_ge_one hprod_bound
  have hden_pos : (0 : ℝ) < |(f.leadingCoeff : ℝ)| ^ (f.natDegree * (f.natDegree - 1)) *
      M ^ (f.natDegree - 1) := by
    have hlc : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf1
    have hH : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf1
    have hd : (1 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hf1
    dsimp [M]
    positivity
  unfold liouvilleDerivLowerBound
  rw [div_le_iff₀' hden_pos]
  exact h1

lemma liouvilleDerivLowerBound_pos {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) :
    0 < liouvilleDerivLowerBound f := by
  unfold liouvilleDerivLowerBound
  have hlc : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf
  have hH : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf
  have hd : (1 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hf
  positivity

lemma liouvilleRootSeparation_pos {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) :
    0 < liouvilleRootSeparation f := by
  unfold liouvilleRootSeparation
  have h1 : 0 < liouvilleDerivLowerBound f := liouvilleDerivLowerBound_pos hf
  have hlc : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf
  have hH : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf
  positivity

/-- **Unconditional Liouville lower bound on `‖f'(ζ)‖` at complex roots**: for every `ℚ`-irreducible
integer polynomial `f` of degree `d ≥ 2` and every complex root `ζ ∈ ℂ` of `f`,
`0 < liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖`. -/
theorem liouville_complex_root_deriv_lower_bound {f : Polynomial ℤ}
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {ζ : ℂ} (hζ : Polynomial.aeval ζ f = 0) :
    0 < liouvilleDerivLowerBound f ∧
      liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖ := by
  have hf1 : 1 ≤ f.natDegree := by omega
  refine ⟨liouvilleDerivLowerBound_pos hf1, ?_⟩
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have : Fact (Irreducible fQ) := ⟨hirr⟩
  have hfQ_ne : fQ ≠ 0 := hirr.ne_zero
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf
    omega
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlcQ_ne : (Int.castRingHom ℚ) f.leadingCoeff ≠ 0 := by simpa using hlc_ne
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    f.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) hlcQ_ne
  let pb : PowerBasis ℚ (AdjoinRoot fQ) := AdjoinRoot.powerBasis hfQ_ne
  have : FiniteDimensional ℚ (AdjoinRoot fQ) := pb.finite
  have hfinrank : Module.finrank ℚ (AdjoinRoot fQ) = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hfQ_deg]
  have halgZ : ((AdjoinRoot.of fQ).comp (Int.castRingHom ℚ)) =
      algebraMap ℤ (AdjoinRoot fQ) := Subsingleton.elim _ _
  have hθ_f : Polynomial.aeval (AdjoinRoot.root fQ) f = 0 := by
    rw [Polynomial.aeval_def, ← halgZ, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  have hderiv_ne : Polynomial.aeval (AdjoinRoot.root fQ) f.derivative ≠ 0 := by
    have hmk : Polynomial.aeval (AdjoinRoot.root fQ) f.derivative =
        AdjoinRoot.mk fQ fQ.derivative := by
      have h1 : fQ.derivative = f.derivative.map (Int.castRingHom ℚ) :=
        Polynomial.derivative_map f (Int.castRingHom ℚ)
      rw [h1, Polynomial.aeval_def, ← halgZ, ← Polynomial.eval₂_map]
      exact AdjoinRoot.aeval_eq (f.derivative.map (Int.castRingHom ℚ))
    rw [hmk, Ne, AdjoinRoot.mk_eq_zero]
    intro hdvd
    have hfQd_ne : fQ.derivative ≠ 0 := by
      intro hd0
      have hc : fQ.derivative.coeff (fQ.natDegree - 1) = 0 := by simp [hd0]
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ fQ.natDegree),
        Polynomial.coeff_natDegree] at hc
      have hlcQ : fQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfQ_ne
      have hdeg_pos : ((fQ.natDegree - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero hlcQ hdeg_pos hc
    have hle : fQ.natDegree ≤ fQ.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hfQd_ne
    have hlt : fQ.derivative.natDegree < fQ.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega : fQ.natDegree ≠ 0)
    omega
  have hζ_fQ : Polynomial.eval₂ (↑(Algebra.ofId ℚ ℂ)) ζ fQ = 0 := by
    rw [Polynomial.eval₂_map,
      show (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ
        from Subsingleton.elim _ _,
      ← Polynomial.aeval_def]
    exact hζ
  let σ₀ : AdjoinRoot fQ →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom fQ (Algebra.ofId ℚ ℂ) ζ hζ_fQ
  have hσ₀_θ : σ₀ (AdjoinRoot.root fQ) = ζ :=
    AdjoinRoot.liftAlgHom_root fQ (Algebra.ofId ℚ ℂ) ζ hζ_fQ
  exact liouville_deriv_bound_in_field hf1 hfinrank hθ_f hderiv_ne σ₀ hσ₀_θ

/-! ## Complete Complex Linear Factorization & Pairwise Root Separation -/

/-- Over `ℂ`, every integer polynomial `f ∈ ℤ[X]` factors completely into `f.natDegree` linear
factors scaled by `f.leadingCoeff`. -/
theorem exists_complex_linear_factorization (f : Polynomial ℤ) :
    ∃ α : Fin f.natDegree → ℂ,
      f.map (Int.castRingHom ℂ) =
        Polynomial.C (f.leadingCoeff : ℂ) *
          ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)) := by
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨fun _ => 0, ?_⟩
    simp
  · let fC : Polynomial ℂ := f.map (Int.castRingHom ℂ)
    have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hlcC_ne : (Int.castRingHom ℂ) f.leadingCoeff ≠ 0 := by simpa using hlc_ne
    have hfC_deg : fC.natDegree = f.natDegree :=
      f.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlcC_ne
    have hfC_lc : fC.leadingCoeff = (f.leadingCoeff : ℂ) := by
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlcC_ne]
      simp
    obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits fC)
    have hm_card : m.card = f.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hm
      have hC_ne : fC.leadingCoeff ≠ 0 := by
        rw [hfC_lc]
        exact_mod_cast hlc_ne
      have hmonic : ∀ p ∈ m.map (fun x => Polynomial.X - Polynomial.C x), p.Monic := by
        intro p hp
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.monic_X_sub_C x
      rw [hfC_deg, Polynomial.natDegree_C_mul hC_ne,
        Polynomial.natDegree_multiset_prod_of_monic _ hmonic] at hdeg
      simpa [Polynomial.natDegree_X_sub_C] using hdeg.symm
    let L : List ℂ := m.toList
    have hL_len : L.length = f.natDegree := by rw [Multiset.length_toList, hm_card]
    let α : Fin f.natDegree → ℂ := fun i => L[i.1]'(by rw [hL_len]; exact i.2)
    refine ⟨α, ?_⟩
    have hlist_eq :
        List.ofFn (fun i : Fin f.natDegree => Polynomial.X - Polynomial.C (α i)) =
          L.map (fun x => Polynomial.X - Polynomial.C x) := by
      refine List.ext_getElem (by simp [hL_len]) (fun k hk1 hk2 => ?_)
      simp [α]
    have hprod_eq :
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)) =
          (m.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
      rw [← List.prod_ofFn, hlist_eq]
      have hmL : (L : Multiset ℂ) = m := Multiset.coe_toList m
      rw [← hmL]
      simp
    dsimp [fC] at hm
    rw [hm, hfC_lc, hprod_eq]

lemma aeval_eq_leadingCoeff_mul_prod_of_factorization {f : Polynomial ℤ}
    {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)))
    (z : ℂ) :
    Polynomial.aeval z f =
      (f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, (z - α i) := by
  have heval : Polynomial.aeval z f = Polynomial.eval z (f.map (Int.castRingHom ℂ)) := by
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heval, hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

lemma aeval_root_of_factorization {f : Polynomial ℤ} {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)))
    (k : Fin f.natDegree) :
    Polynomial.aeval (α k) f = 0 := by
  rw [aeval_eq_leadingCoeff_mul_prod_of_factorization hfac]
  have h0 : ∏ i : Fin f.natDegree, (α k - α i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  rw [h0, mul_zero]

lemma exists_index_of_aeval_eq_zero {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree)
    {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)))
    {ζ : ℂ} (hζ : Polynomial.aeval ζ f = 0) :
    ∃ k : Fin f.natDegree, ζ = α k := by
  rw [aeval_eq_leadingCoeff_mul_prod_of_factorization hfac] at hζ
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf
    omega
  have hlc_ne : (f.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hprod0 : ∏ i : Fin f.natDegree, (ζ - α i) = 0 :=
    (mul_eq_zero.mp hζ).resolve_left hlc_ne
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod0
  exact ⟨k, sub_eq_zero.mp hk⟩

lemma aeval_derivative_eq_leadingCoeff_mul_prod_erase {f : Polynomial ℤ}
    {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)))
    (k : Fin f.natDegree) :
    Polynomial.aeval (α k) f.derivative =
      (f.leadingCoeff : ℂ) * ∏ i ∈ Finset.univ.erase k, (α k - α i) := by
  have hmap_deriv : f.derivative.map (Int.castRingHom ℂ) =
      (f.map (Int.castRingHom ℂ)).derivative :=
    (Polynomial.derivative_map f (Int.castRingHom ℂ)).symm
  have heval : Polynomial.aeval (α k) f.derivative =
      Polynomial.eval (α k) (f.derivative.map (Int.castRingHom ℂ)) := by
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heval, hmap_deriv, hfac, Polynomial.derivative_C_mul]
  have hprod_deriv :
      (∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i))).derivative =
        ∑ j : Fin f.natDegree,
          ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α i)) := by
    change ((Finset.univ.val.map (fun i : Fin f.natDegree =>
        Polynomial.X - Polynomial.C (α i))).prod).derivative = _
    rw [Polynomial.derivative_prod]
    change (Finset.univ.val.map _).sum = Finset.univ.sum _
    congr 1
    refine Multiset.map_congr rfl (fun j _ => ?_)
    have hderiv1 : (Polynomial.X - Polynomial.C (α j)).derivative = 1 := by simp
    rw [hderiv1, mul_one, ← Finset.erase_val]
    rfl
  rw [hprod_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp
  · intro j _ hjk
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) ?_
    simp
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Unconditional Liouville complex root-separation theorem**: for every `ℚ`-irreducible
integer polynomial `f` of degree `d ≥ 2` and every complex linear factorization of `f`, all `d`
roots are distinct (`Function.Injective α`) and separated pairwise by at least
`liouvilleRootSeparation f > 0`. -/
theorem liouville_complex_root_separation {f : Polynomial ℤ}
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i))) :
    0 < liouvilleRootSeparation f ∧ Function.Injective α ∧
      ∀ i j : Fin f.natDegree, i ≠ j → liouvilleRootSeparation f ≤ ‖α i - α j‖ := by
  have hf1 : 1 ≤ f.natDegree := by omega
  have hsep_pos : 0 < liouvilleRootSeparation f := liouvilleRootSeparation_pos hf1
  have hbound : ∀ i j : Fin f.natDegree, i ≠ j → liouvilleRootSeparation f ≤ ‖α i - α j‖ := by
    intro i j hij
    have hroot_i : Polynomial.aeval (α i) f = 0 := aeval_root_of_factorization hfac i
    have hderiv_lb : liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval (α i) f.derivative‖ :=
      (liouville_complex_root_deriv_lower_bound hf hirr hroot_i).2
    rw [aeval_derivative_eq_leadingCoeff_mul_prod_erase hfac i, norm_mul,
      Complex.norm_intCast, norm_prod] at hderiv_lb
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem] at hderiv_lb
    let S : Finset (Fin f.natDegree) := (Finset.univ.erase i).erase j
    have hS_card : S.card = f.natDegree - 2 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hdiff_le : ∀ r ∈ S, ‖α i - α r‖ ≤ 2 * (1 + polyOneNorm f) := by
      intro r _
      have hi_le : ‖α i‖ ≤ 1 + polyOneNorm f :=
        complex_root_norm_le_one_add_polyOneNorm hf1 hroot_i
      have hr_le : ‖α r‖ ≤ 1 + polyOneNorm f :=
        complex_root_norm_le_one_add_polyOneNorm hf1 (aeval_root_of_factorization hfac r)
      calc
        ‖α i - α r‖ ≤ ‖α i‖ + ‖α r‖ := norm_sub_le _ _
        _ ≤ 2 * (1 + polyOneNorm f) := by linarith
    have hS_prod : ∏ r ∈ S, ‖α i - α r‖ ≤ (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2) := by
      calc
        ∏ r ∈ S, ‖α i - α r‖ ≤ ∏ _r ∈ S, (2 * (1 + polyOneNorm f)) :=
          finset_prod_le_prod_real _ _ _ (fun r _ => norm_nonneg (α i - α r)) hdiff_le
        _ = (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2) := by
          rw [Finset.prod_const, hS_card]
    have hden_pos : (0 : ℝ) < |(f.leadingCoeff : ℝ)| *
        (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2) := by
      have hlc : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf1
      have hH : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf1
      positivity
    have hmul_le : liouvilleDerivLowerBound f ≤
        (|(f.leadingCoeff : ℝ)| * (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2)) *
          ‖α i - α j‖ := by
      calc
        liouvilleDerivLowerBound f
            ≤ |(f.leadingCoeff : ℝ)| * (‖α i - α j‖ * ∏ r ∈ S, ‖α i - α r‖) := hderiv_lb
        _ ≤ |(f.leadingCoeff : ℝ)| *
              (‖α i - α j‖ * (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left hS_prod (norm_nonneg _)
        _ = (|(f.leadingCoeff : ℝ)| * (2 * (1 + polyOneNorm f)) ^ (f.natDegree - 2)) *
              ‖α i - α j‖ := by ring
    unfold liouvilleRootSeparation
    rw [div_le_iff₀' hden_pos]
    exact hmul_le
  have hinj : Function.Injective α := by
    intro i j h_eq
    by_contra hij
    have hle := hbound i j hij
    rw [h_eq, sub_self, norm_zero] at hle
    linarith
  exact ⟨hsep_pos, hinj, hbound⟩

/-! ## Homogenised Binary Form Factorisation & Hypothesis-Free Full Effective Thue Bound -/

lemma thueBinaryForm_cast_eq_leadingCoeff_mul_prod {f : Polynomial ℤ}
    {α : Fin f.natDegree → ℂ}
    (hfac : f.map (Int.castRingHom ℂ) =
      Polynomial.C (f.leadingCoeff : ℂ) *
        ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (α i)))
    (x y : ℤ) :
    (thueBinaryForm f x y : ℂ) =
      (f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, ((x : ℂ) - (y : ℂ) * α i) := by
  unfold thueBinaryForm
  push_cast
  by_cases hy : y = 0
  · subst hy
    simp only [Int.cast_zero]
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ i ∈ Finset.range f.natDegree,
        (f.coeff i : ℂ) * (x : ℂ) ^ i * (0 : ℂ) ^ (f.natDegree - i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hne : f.natDegree - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
      simp [zero_pow hne]
    rw [hsum0, zero_add, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
    simp [Finset.prod_const]
  · have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    have hlhs :
        ∑ i ∈ Finset.range (f.natDegree + 1),
            (f.coeff i : ℂ) * (x : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i) =
          (y : ℂ) ^ f.natDegree * Polynomial.aeval ((x : ℂ) / (y : ℂ)) f := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_split : (y : ℂ) ^ f.natDegree =
          (y : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      simp only [Algebra.smul_def, eq_intCast, div_pow]
      rw [hpow_split]
      have hcancel : (x : ℂ) ^ i / (y : ℂ) ^ i * (y : ℂ) ^ i = (x : ℂ) ^ i :=
        div_mul_cancel₀ _ (pow_ne_zero i hyC)
      calc
        (f.coeff i : ℂ) * (x : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i)
            = (f.coeff i : ℂ) * ((x : ℂ) ^ i / (y : ℂ) ^ i * (y : ℂ) ^ i) *
                (y : ℂ) ^ (f.natDegree - i) := by rw [hcancel]
        _ = ((y : ℂ) ^ i * (y : ℂ) ^ (f.natDegree - i)) *
              ((f.coeff i : ℂ) * ((x : ℂ) ^ i / (y : ℂ) ^ i)) := by ring
    rw [hlhs, aeval_eq_leadingCoeff_mul_prod_of_factorization hfac]
    have hy_prod : (y : ℂ) ^ f.natDegree *
        ∏ i : Fin f.natDegree, ((x : ℂ) / (y : ℂ) - α i) =
        ∏ i : Fin f.natDegree, ((x : ℂ) - (y : ℂ) * α i) := by
      have hy_const : (y : ℂ) ^ f.natDegree = ∏ _i : Fin f.natDegree, (y : ℂ) := by
        simp [Finset.prod_const]
      rw [hy_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [mul_sub, mul_div_cancel₀ _ hyC]
    calc
      (y : ℂ) ^ f.natDegree *
          ((f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, ((x : ℂ) / (y : ℂ) - α i))
          = (f.leadingCoeff : ℂ) *
              ((y : ℂ) ^ f.natDegree * ∏ i : Fin f.natDegree, ((x : ℂ) / (y : ℂ) - α i)) := by
            ring
      _ = (f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, ((x : ℂ) - (y : ℂ) * α i) := by
            rw [hy_prod]

lemma thueBinaryForm_neg_neg (f : Polynomial ℤ) (x y : ℤ) :
    |thueBinaryForm f (-x) (-y)| = |thueBinaryForm f x y| := by
  have heq : thueBinaryForm f (-x) (-y) = (-1 : ℤ) ^ f.natDegree * thueBinaryForm f x y := by
    unfold thueBinaryForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hneg_x : (-x) ^ i = (-1 : ℤ) ^ i * x ^ i := neg_eq_neg_one_mul x ▸ mul_pow (-1) x i
    have hneg_y : (-y) ^ (f.natDegree - i) = (-1 : ℤ) ^ (f.natDegree - i) * y ^ (f.natDegree - i) :=
      neg_eq_neg_one_mul y ▸ mul_pow (-1) y (f.natDegree - i)
    have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (f.natDegree - i) = (-1 : ℤ) ^ f.natDegree := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [hneg_x, hneg_y]
    calc
      f.coeff i * ((-1 : ℤ) ^ i * x ^ i) * ((-1 : ℤ) ^ (f.natDegree - i) * y ^ (f.natDegree - i))
          = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (f.natDegree - i)) *
              (f.coeff i * x ^ i * y ^ (f.natDegree - i)) := by ring
      _ = (-1 : ℤ) ^ f.natDegree * (f.coeff i * x ^ i * y ^ (f.natDegree - i)) := by rw [hpow]
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Unconditional `x`-coordinate domination**: for every `f ∈ ℤ[X]` with `1 ≤ f.natDegree`,
every `m : ℕ`, and every `(x, y) ∈ ℤ × ℤ` (including `y = 0`) satisfying
`|thueBinaryForm f x y| ≤ m`, `|x| ≤ (1 + polyOneNorm f) * |y| + m + 1`. -/
theorem abs_x_le_of_thueBinaryForm_le {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree)
    {m : ℕ} {x y : ℤ} (hF : |thueBinaryForm f x y| ≤ (m : ℤ)) :
    |(x : ℝ)| ≤ (1 + polyOneNorm f) * |(y : ℝ)| + (m : ℝ) + 1 := by
  obtain ⟨α, hfac⟩ := exists_complex_linear_factorization f
  by_contra hgt
  push Not at hgt
  let u : ℝ := |(x : ℝ)| - (1 + polyOneNorm f) * |(y : ℝ)|
  have hu_gt : (m : ℝ) + 1 < u := by
    dsimp [u]
    linarith
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfactor_ge : ∀ i : Fin f.natDegree, u ≤ ‖(x : ℂ) - (y : ℂ) * α i‖ := by
    intro i
    have hα_le : ‖α i‖ ≤ 1 + polyOneNorm f :=
      complex_root_norm_le_one_add_polyOneNorm hf (aeval_root_of_factorization hfac i)
    have htri : ‖(x : ℂ)‖ - ‖(y : ℂ) * α i‖ ≤ ‖(x : ℂ) - (y : ℂ) * α i‖ :=
      norm_sub_norm_le _ _
    rw [Complex.norm_intCast, norm_mul, Complex.norm_intCast] at htri
    have hmul : |(y : ℝ)| * ‖α i‖ ≤ (1 + polyOneNorm f) * |(y : ℝ)| := by
      nlinarith [abs_nonneg (y : ℝ)]
    dsimp [u]
    linarith
  have hprod_ge : u ^ f.natDegree ≤ ∏ i : Fin f.natDegree, ‖(x : ℂ) - (y : ℂ) * α i‖ := by
    calc
      u ^ f.natDegree = ∏ _i : Fin f.natDegree, u := by simp [Finset.prod_const]
      _ ≤ ∏ i : Fin f.natDegree, ‖(x : ℂ) - (y : ℂ) * α i‖ :=
        finset_prod_le_prod_real _ _ _ (fun _ _ => le_trans zero_le_one hu_ge1) (fun i _ => hfactor_ge i)
  have hpow_ge_u : u ≤ u ^ f.natDegree := by
    simpa using pow_le_pow_right₀ hu_ge1 hf
  have hlc1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf
  have hF_norm : |(thueBinaryForm f x y : ℝ)| =
      |(f.leadingCoeff : ℝ)| * ∏ i : Fin f.natDegree, ‖(x : ℂ) - (y : ℂ) * α i‖ := by
    have h1 := congrArg (fun z : ℂ => ‖z‖)
      (thueBinaryForm_cast_eq_leadingCoeff_mul_prod hfac x y)
    simpa [norm_mul, norm_prod, Complex.norm_intCast] using h1
  have hF_real : |(thueBinaryForm f x y : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hF
  have hcontra : (m : ℝ) + 1 < |(thueBinaryForm f x y : ℝ)| := by
    calc
      (m : ℝ) + 1 < u := hu_gt
      _ ≤ 1 * u ^ f.natDegree := by linarith
      _ ≤ |(f.leadingCoeff : ℝ)| * ∏ i : Fin f.natDegree, ‖(x : ℂ) - (y : ℂ) * α i‖ :=
          mul_le_mul hlc1 hprod_ge (pow_nonneg (by linarith) _) (abs_nonneg _)
      _ = |(thueBinaryForm f x y : ℝ)| := hF_norm.symm
  linarith

lemma abs_y_le_explicitThueYBound_of_pos (hRoth : EffectiveRothStatement)
    {f : Polynomial ℤ} (hf : 3 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {m : ℕ} {x y : ℤ} (hy : 0 < y) (hF : |thueBinaryForm f x y| ≤ (m : ℤ)) :
    (y : ℝ) ≤ explicitThueYBound f m := by
  have hf2 : 2 ≤ f.natDegree := by omega
  have hf1 : 1 ≤ f.natDegree := by omega
  obtain ⟨α, hfac⟩ := exists_complex_linear_factorization f
  obtain ⟨hδ_pos, _hinj, hsep⟩ := liouville_complex_root_separation hf2 hirr hfac
  let z : ℂ := ((x : ℝ) / (y : ℝ) : ℂ)
  have hne_univ : (Finset.univ : Finset (Fin f.natDegree)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ (fun i => ‖z - α i‖) hne_univ
  have hother_ge : ∀ i ∈ Finset.univ.erase k, liouvilleRootSeparation f / 2 ≤ ‖z - α i‖ := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hsep_ki : liouvilleRootSeparation f ≤ ‖α k - α i‖ := hsep k i hik.symm
    have hmin_i : ‖z - α k‖ ≤ ‖z - α i‖ := hk_min i (Finset.mem_univ i)
    have htri : ‖α k - α i‖ ≤ ‖z - α k‖ + ‖z - α i‖ := by
      calc
        ‖α k - α i‖ = ‖(α k - z) + (z - α i)‖ := by ring_nf
        _ ≤ ‖α k - z‖ + ‖z - α i‖ := norm_add_le _ _
        _ = ‖z - α k‖ + ‖z - α i‖ := by rw [norm_sub_rev]
    linarith
  have herase_card : (Finset.univ.erase k).card = f.natDegree - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hprod_other :
      (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1) ≤
        ∏ i ∈ Finset.univ.erase k, ‖z - α i‖ := by
    calc
      (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1)
          = ∏ _i ∈ Finset.univ.erase k, (liouvilleRootSeparation f / 2) := by
            rw [Finset.prod_const, herase_card]
      _ ≤ ∏ i ∈ Finset.univ.erase k, ‖z - α i‖ :=
            finset_prod_le_prod_real _ _ _ (fun _ _ => (half_pos hδ_pos).le) hother_ge
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hF_real : |(thueBinaryForm f x y : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hF
  have hF_factor :
      |(thueBinaryForm f x y : ℝ)| =
        (y : ℝ) ^ f.natDegree * |(f.leadingCoeff : ℝ)| *
          (‖z - α k‖ * ∏ i ∈ Finset.univ.erase k, ‖z - α i‖) := by
    have h1 := congrArg (fun w : ℂ => ‖w‖)
      (thueBinaryForm_cast_eq_leadingCoeff_mul_prod hfac x y)
    simp only [Complex.norm_intCast, norm_mul, norm_prod] at h1
    have hpull_y :
        ∏ i : Fin f.natDegree, ‖(x : ℂ) - (y : ℂ) * α i‖ =
          (y : ℝ) ^ f.natDegree * ∏ i : Fin f.natDegree, ‖z - α i‖ := by
      have hy_const : (y : ℝ) ^ f.natDegree = ∏ _i : Fin f.natDegree, (y : ℝ) := by
        simp [Finset.prod_const]
      rw [hy_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hy_norm : (y : ℝ) = ‖(y : ℂ)‖ := by
        rw [Complex.norm_intCast, abs_of_pos hy_pos]
      rw [hy_norm, ← norm_mul]
      congr 1
      dsimp [z]
      rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)]
    rw [h1, hpull_y, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hlc1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := one_le_abs_leadingCoeff_of_pos_natDegree hf1
  by_cases him : (α k).im = 0
  · -- Case A: nearest root α k is real
    let r : ℝ := (α k).re
    have hαk_eq : α k = (r : ℂ) := by
      apply Complex.ext <;> simp [r, him]
    have hr_root : Polynomial.aeval r f = 0 := by
      have hC : ((Polynomial.aeval r f : ℝ) : ℂ) = 0 := by
        have hmap : ((Polynomial.aeval r f : ℝ) : ℂ) = Polynomial.aeval (r : ℂ) f := by
          rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [Algebra.smul_def]
        rw [hmap, ← hαk_eq]
        exact aeval_root_of_factorization hfac k
      exact_mod_cast hC
    by_cases hlog :
        (rothExplicitThreshold f.natDegree 1 : ℝ) * (1 + Real.log (polyOneNorm f)) ≤
          Real.log (y : ℝ)
    · have hlog' :
          (rothExplicitThreshold f.natDegree 1 : ℝ) *
            (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) := hlog
      have hroth_raw := hRoth 1 f hf2 hirr r hr_root x y hy hlog'
      have hroth_lb :
          (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)) < |r - (x : ℝ) / (y : ℝ)| := by
        simpa only [Nat.cast_one] using hroth_raw
      have hdist_eq : ‖z - α k‖ = |r - (x : ℝ) / (y : ℝ)| := by
        have hcast : z - (r : ℂ) = (((x : ℝ) / (y : ℝ) - r : ℝ) : ℂ) := by
          dsimp [z]
          simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_intCast]
        rw [hαk_eq, hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      let C₁ : ℝ := |(f.leadingCoeff : ℝ)| * (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1)
      have hC₁_pos : 0 < C₁ := by
        dsimp [C₁]
        positivity
      have hy_rpow : (y : ℝ) ^ (1 / 2 : ℝ) ≤
          (y : ℝ) ^ f.natDegree * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hy_pos]
        apply Real.rpow_le_rpow_of_exponent_le hy_ge1
        have hd3 : (3 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hf
        linarith
      have hsqrt_le : (y : ℝ) ^ (1 / 2 : ℝ) * C₁ ≤ (m : ℝ) := by
        calc
          (y : ℝ) ^ (1 / 2 : ℝ) * C₁
              ≤ ((y : ℝ) ^ f.natDegree * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1))) * C₁ :=
                mul_le_mul_of_nonneg_right hy_rpow hC₁_pos.le
          _ ≤ ((y : ℝ) ^ f.natDegree * ‖z - α k‖) * C₁ := by
                rw [hdist_eq]
                refine mul_le_mul_of_nonneg_right ?_ hC₁_pos.le
                exact mul_le_mul_of_nonneg_left hroth_lb.le (by positivity)
          _ = (y : ℝ) ^ f.natDegree * |(f.leadingCoeff : ℝ)| *
                (‖z - α k‖ * (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1)) := by
                dsimp [C₁]
                ring
          _ ≤ (y : ℝ) ^ f.natDegree * |(f.leadingCoeff : ℝ)| *
                (‖z - α k‖ * ∏ i ∈ Finset.univ.erase k, ‖z - α i‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hprod_other (norm_nonneg _)
          _ = |(thueBinaryForm f x y : ℝ)| := hF_factor.symm
          _ ≤ (m : ℝ) := hF_real
      have hdiv : (y : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) / C₁ :=
        (le_div_iff₀ hC₁_pos).mpr hsqrt_le
      have hy_sq : (y : ℝ) ≤ ((m : ℝ) / C₁) ^ 2 := by
        have hsq : ((y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((m : ℝ) / C₁) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiv 2
        have hlhs : ((y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (y : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
          norm_num
        rwa [hlhs] at hsq
      unfold explicitThueYBound
      exact le_max_of_le_right (le_max_of_le_left hy_sq)
    · push Not at hlog
      have hy_exp : (y : ℝ) ≤
          Real.exp ((rothExplicitThreshold f.natDegree 1 : ℝ) *
            (1 + Real.log (polyOneNorm f))) := by
        rw [← Real.exp_log hy_pos]
        exact (Real.exp_lt_exp.mpr hlog).le
      unfold explicitThueYBound
      exact le_max_of_le_left hy_exp
  · -- Case B: nearest root α k is non-real, so star (α k) is another root separated by δ(f)
    have hconj_root : Polynomial.aeval (starRingEnd ℂ (α k)) f = 0 := by
      have hmap : Polynomial.aeval (starRingEnd ℂ (α k)) f =
          starRingEnd ℂ (Polynomial.aeval (α k) f) := by
        rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Algebra.smul_def]
      rw [hmap, aeval_root_of_factorization hfac k, map_zero]
    obtain ⟨j, hj⟩ := exists_index_of_aeval_eq_zero hf1 hfac hconj_root
    have hjk : k ≠ j := by
      intro h_eq
      subst h_eq
      have him_eq := congrArg Complex.im hj
      simp at him_eq
      have him0 : (α k).im = 0 := by linarith
      exact him him0
    have hsep_conj : liouvilleRootSeparation f ≤ ‖α k - starRingEnd ℂ (α k)‖ := by
      rw [hj]
      exact hsep k j hjk
    have hconj_diff : α k - starRingEnd ℂ (α k) = ((2 * (α k).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul]
    have him_ge : liouvilleRootSeparation f / 2 ≤ |(α k).im| := by
      rw [hconj_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos two_pos] at hsep_conj
      linarith
    have hz_ge : liouvilleRootSeparation f / 2 ≤ ‖z - α k‖ := by
      have him_z : |(z - α k).im| ≤ ‖z - α k‖ := Complex.abs_im_le_norm (z - α k)
      have hz_im : (z - α k).im = -(α k).im := by simp [z]
      rw [hz_im, abs_neg] at him_z
      exact him_ge.trans him_z
    let C₂ : ℝ := |(f.leadingCoeff : ℝ)| * (liouvilleRootSeparation f / 2) ^ f.natDegree
    have hC₂_pos : 0 < C₂ := by
      dsimp [C₂]
      positivity
    have hy_le_yd : (y : ℝ) ≤ (y : ℝ) ^ f.natDegree := by
      simpa using pow_le_pow_right₀ hy_ge1 hf1
    have hy_C₂ : (y : ℝ) * C₂ ≤ (m : ℝ) := by
      have hpow_split : (liouvilleRootSeparation f / 2) *
          (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1) =
          (liouvilleRootSeparation f / 2) ^ f.natDegree := by
        rw [← pow_succ', Nat.sub_add_cancel hf1]
      calc
        (y : ℝ) * C₂ ≤ (y : ℝ) ^ f.natDegree * C₂ :=
          mul_le_mul_of_nonneg_right hy_le_yd hC₂_pos.le
        _ = (y : ℝ) ^ f.natDegree * |(f.leadingCoeff : ℝ)| *
              ((liouvilleRootSeparation f / 2) *
                (liouvilleRootSeparation f / 2) ^ (f.natDegree - 1)) := by
              dsimp [C₂]
              rw [← hpow_split]
              ring
        _ ≤ (y : ℝ) ^ f.natDegree * |(f.leadingCoeff : ℝ)| *
              (‖z - α k‖ * ∏ i ∈ Finset.univ.erase k, ‖z - α i‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hz_ge hprod_other (by positivity) (norm_nonneg _)
        _ = |(thueBinaryForm f x y : ℝ)| := hF_factor.symm
        _ ≤ (m : ℝ) := hF_real
    have hy_div : (y : ℝ) ≤ (m : ℝ) / C₂ := (le_div_iff₀ hC₂_pos).mpr hy_C₂
    unfold explicitThueYBound
    exact le_max_of_le_right (le_max_of_le_right hy_div)

/-- **Hypothesis-free full-coordinate `(x, y)` effective Thue theorem from `EffectiveRothStatement`
alone**: assuming only `EffectiveRothStatement`, for every `ℚ`-irreducible integer polynomial `f`
of degree `d ≥ 3`, every `m : ℕ`, and **every** integer pair `(x, y) ∈ ℤ × ℤ` satisfying
`|thueBinaryForm f x y| ≤ m`,
`max |(x : ℝ)| |(y : ℝ)| ≤ explicitFullThueCoordBound f m`. -/
theorem effectiveRoth_implies_full_thue_coordinate_bound
    (hRoth : EffectiveRothStatement)
    (f : Polynomial ℤ) (hf : 3 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (m : ℕ) (x y : ℤ)
    (hThue : |thueBinaryForm f x y| ≤ (m : ℤ)) :
    max |(x : ℝ)| |(y : ℝ)| ≤ explicitFullThueCoordBound f m := by
  have hf1 : 1 ≤ f.natDegree := by omega
  have hH1 : (1 : ℝ) ≤ polyOneNorm f := one_le_polyOneNorm_of_pos_natDegree hf1
  have hY_nonneg : (0 : ℝ) ≤ explicitThueYBound f m := by
    unfold explicitThueYBound
    exact le_max_of_le_left (Real.exp_pos _).le
  have hy_bound : |(y : ℝ)| ≤ explicitThueYBound f m := by
    rcases lt_trichotomy y 0 with hylt | rfl | hygt
    · have hpos : 0 < -y := neg_pos.mpr hylt
      have hF_neg : |thueBinaryForm f (-x) (-y)| ≤ (m : ℤ) := by
        rwa [thueBinaryForm_neg_neg]
      have hle := abs_y_le_explicitThueYBound_of_pos hRoth hf hirr hpos hF_neg
      have habs : |(y : ℝ)| = ((-y : ℤ) : ℝ) := by
        push_cast
        exact abs_of_neg (by exact_mod_cast hylt)
      rwa [habs]
    · simpa using hY_nonneg
    · have habs : |(y : ℝ)| = (y : ℝ) := abs_of_pos (by exact_mod_cast hygt)
      rw [habs]
      exact abs_y_le_explicitThueYBound_of_pos hRoth hf hirr hygt hThue
  have hx_dom : |(x : ℝ)| ≤ (1 + polyOneNorm f) * |(y : ℝ)| + (m : ℝ) + 1 :=
    abs_x_le_of_thueBinaryForm_le hf1 hThue
  have hx_bound : |(x : ℝ)| ≤ explicitFullThueCoordBound f m := by
    unfold explicitFullThueCoordBound
    nlinarith
  have hy_full : |(y : ℝ)| ≤ explicitFullThueCoordBound f m := by
    unfold explicitFullThueCoordBound
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact max_le hx_bound hy_full

/-- **Effective finiteness of Thue equations from `EffectiveRothStatement` alone**: for every
`ℚ`-irreducible integer polynomial `f` of degree `d ≥ 3` and every `m : ℕ`, the full integer
solution set `{(x, y) ∈ ℤ × ℤ | |thueBinaryForm f x y| ≤ m}` is finite and contained in the
explicit integer box `[-⌊B⌋₊, ⌊B⌋₊]²` with `B = explicitFullThueCoordBound f m`. -/
theorem effectiveRoth_implies_finite_thue_solutions
    (hRoth : EffectiveRothStatement)
    (f : Polynomial ℤ) (hf : 3 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (m : ℕ) :
    let B : ℤ := (⌊explicitFullThueCoordBound f m⌋₊ : ℤ)
    {p : ℤ × ℤ | |thueBinaryForm f p.1 p.2| ≤ (m : ℤ)} ⊆
        ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∧
      {p : ℤ × ℤ | |thueBinaryForm f p.1 p.2| ≤ (m : ℤ)}.Finite := by
  intro B
  have hsub :
      {p : ℤ × ℤ | |thueBinaryForm f p.1 p.2| ≤ (m : ℤ)} ⊆
        ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro p hp
    have hmax := effectiveRoth_implies_full_thue_coordinate_bound hRoth f hf hirr m p.1 p.2 hp
    have hB_nonneg : 0 ≤ explicitFullThueCoordBound f m :=
      le_trans (abs_nonneg _) ((le_max_left _ _).trans hmax)
    have hx_abs : |p.1| ≤ B := by
      have hx_real : |(p.1 : ℝ)| ≤ explicitFullThueCoordBound f m :=
        (le_max_left _ _).trans hmax
      have hcastZ : (p.1.natAbs : ℤ) = |p.1| := Int.natCast_natAbs p.1
      have hcastR : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by
        rw [← Int.cast_natCast, hcastZ, Int.cast_abs]
      have hx_nat : p.1.natAbs ≤ ⌊explicitFullThueCoordBound f m⌋₊ :=
        Nat.le_floor (hcastR.symm ▸ hx_real)
      dsimp [B]
      rw [← hcastZ]
      exact_mod_cast hx_nat
    have hy_abs : |p.2| ≤ B := by
      have hy_real : |(p.2 : ℝ)| ≤ explicitFullThueCoordBound f m :=
        (le_max_right _ _).trans hmax
      have hcastZ : (p.2.natAbs : ℤ) = |p.2| := Int.natCast_natAbs p.2
      have hcastR : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by
        rw [← Int.cast_natCast, hcastZ, Int.cast_abs]
      have hy_nat : p.2.natAbs ≤ ⌊explicitFullThueCoordBound f m⌋₊ :=
        Nat.le_floor (hcastR.symm ▸ hy_real)
      dsimp [B]
      rw [← hcastZ]
      exact_mod_cast hy_nat
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩
  exact ⟨hsub, ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).finite_toSet).subset hsub⟩

end TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing
