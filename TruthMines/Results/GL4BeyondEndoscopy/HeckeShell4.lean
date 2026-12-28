-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IdentityReduction
public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-!
# Finite-Place Determinant-Shell Spherical Hecke Satake Transform and Representation Traces

Proves **Clause (2)** of `Claim.gl4_beyond_endoscopy_isolation` (together with the finite-place
global product multipliability guards in **Clause (5)**) at every finite place `v` of `ℚ` and
every degree `k : ℕ`:
1. `finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k) = hsymmLaurent4 k`,
2. `localTrivialTrace4 v (detShellHeckeOperator4 v k) = (√q)^{3k} ∏_{j=1}^3 (1 - q^{-(k+j)}) / (1 - q^{-j})`,
3. `localPrincipalSeriesTrace4 v (detShellHeckeOperator4 v k) = Nat.choose (k + 3) 3`,
4. `localTrivialTrace4 v 1 = 1` and `localPrincipalSeriesTrace4 v 1 = 1`,
5. `Multipliable` and exact `tprod` evaluations for `globalTrivialTrace4` and `globalPrincipalSeriesTrace4`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Filter MeasureTheory MeasureTheory.Measure NumberField Polynomial Set
open scoped BigOperators Classical ENNReal Matrix Polynomial Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical

noncomputable section

/-! ## 1. One-Dimensional `LinearMap.trace` & Unit Trace Evaluations -/

private lemma trace_of_linearEquiv_complex {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (e : W ≃ₗ[ℂ] ℂ) (T : Module.End ℂ W) (c : ℂ) (hT : ∀ w : W, T w = c • w) :
    LinearMap.trace ℂ W T = c := by
  let b : Module.Basis Unit ℂ W := (Module.Basis.singleton Unit ℂ).map e.symm
  have hTeq : T = c • (LinearMap.id : Module.End ℂ W) := LinearMap.ext fun w => by
    simp [hT w]
  rw [hTeq, map_smul, LinearMap.trace_eq_matrix_trace ℂ b LinearMap.id,
      LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_unit, Nat.cast_one,
      smul_eq_mul, mul_one]

private def trivialSphericalEquiv4 (v : FinPlace ℚ) :
    sphericalInvariants v (trivialLocalRep4 v) ≃ₗ[ℂ] ℂ where
  toFun w := w.val
  invFun z := ⟨z, fun _ => rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localTrivialTrace4_one (v : FinPlace ℚ) :
    localTrivialTrace4 v 1 = 1 := by
  unfold localTrivialTrace4
  exact trace_of_linearEquiv_complex (trivialSphericalEquiv4 v) _ 1 fun w => by
    rw [_root_.map_one, Module.End.one_apply, one_smul]

theorem localPrincipalSeriesTrace4_one (v : FinPlace ℚ) :
    localPrincipalSeriesTrace4 v 1 = 1 := by
  unfold localPrincipalSeriesTrace4
  exact trace_of_linearEquiv_complex (sphericalEvaluationEquiv v (fun _ : Fin 4 => (1 : ℂˣ))) _ 1
    fun w => by rw [_root_.map_one, Module.End.one_apply, one_smul]

lemma principalSeriesTrace_eq_satake_eval (v : FinPlace ℚ) (α : Fin 4 → ℂˣ) (t : LocalHecke 4 v) :
    LinearMap.trace ℂ (UnramifiedSphericalSpace v α) (principalHeckeAction v α t) =
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake 3 v t) := by
  refine trace_of_linearEquiv_complex (sphericalEvaluationEquiv v α) _ _ fun w => ?_
  exact finitePlaceNormalizedSatake_eigenvalue 3 v α t w

/-! ## 2. Trivial Representation Matching the Satake Inducing Tuple `(√q^3, √q, √q⁻¹, √q⁻³)` -/

/-- Satake inducing tuple `(q^{3/2}, q^{1/2}, q^{-1/2}, q^{-3/2})` whose Borel half-modulus twist
is identically `1`, realizing the trivial representation inside `UnramifiedSphericalSpace`. -/
def trivialInducing4 (v : FinPlace ℚ) : Fin 4 → ℂˣ :=
  ![residueCardSqrt v ^ (3 : ℤ),
    residueCardSqrt v ^ (1 : ℤ),
    residueCardSqrt v ^ (-1 : ℤ),
    residueCardSqrt v ^ (-3 : ℤ)]

private lemma positiveRootOrderSum4_eq (d : Fin 4 → ℤ) :
    positiveRootOrderSum d = -3 * d 0 - d 1 + d 2 + 3 * d 3 := by
  have hp : positiveRootPairs 4 =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  unfold positiveRootOrderSum
  rw [hp,
      Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),
      Finset.sum_singleton]
  dsimp only []
  omega

private lemma normalizedUnramifiedCharacter_trivialInducing4 (v : FinPlace ℚ)
    (b : upperBorel (F := (Place.fin v).Completion) 4) :
    normalizedUnramifiedCharacter v (trivialInducing4 v) b = 1 := by
  let d : Fin 4 → ℤ := fun i => v.ord (upperBorelDiagonal 4 b i)
  change unramifiedBorelCharacter v (trivialInducing4 v) b * borelHalfModulus v 4 b = 1
  rw [borelHalfModulus_eq_zpow]
  change (∏ i : Fin 4, trivialInducing4 v i ^ d i) *
    residueCardSqrt v ^ positiveRootOrderSum d = 1
  rw [Fin.prod_univ_four]
  have h0 : trivialInducing4 v 0 = residueCardSqrt v ^ (3 : ℤ) := rfl
  have h1 : trivialInducing4 v 1 = residueCardSqrt v ^ (1 : ℤ) := rfl
  have h2 : trivialInducing4 v 2 = residueCardSqrt v ^ (-1 : ℤ) := rfl
  have h3 : trivialInducing4 v 3 = residueCardSqrt v ^ (-3 : ℤ) := rfl
  rw [h0, h1, h2, h3]
  simp only [← _root_.zpow_mul, ← _root_.zpow_add]
  rw [positiveRootOrderSum4_eq]
  have hexp : 3 * d 0 + 1 * d 1 + -1 * d 2 + -3 * d 3 +
      (-3 * d 0 - d 1 + d 2 + 3 * d 3) = 0 := by omega
  rw [hexp, zpow_zero]

private lemma normalizedSphericalVector_trivialInducing4_eq_one (v : FinPlace ℚ)
    (g : FinitePlaceGL 4 v) :
    (normalizedSphericalVector v (trivialInducing4 v)).valueAt v (trivialInducing4 v) g = 1 := by
  let bk := borelIntegralFactor v g
  rw [bk.property, normalizedSphericalVector_apply,
      normalizedUnramifiedCharacter_trivialInducing4, Units.val_one]

private lemma localHeckeAction_cartan4 (v : FinPlace ℚ) (ell : AscendingWeight 4)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (FinitePlaceGL 4 v) V) :
    localHeckeAction v ρ (cartanOperator v ell) =
      sphericalHeckeOperator v (uniformizerDiagonal v ell.val) ρ :=
  cartanHeckeAction_eq v (uniformizerDiagonal v ell.val) ρ

private lemma trivialLocalRep4_cartan_action (v : FinPlace ℚ) (ell : AscendingWeight 4)
    (w : sphericalInvariants v (trivialLocalRep4 v)) :
    localHeckeAction v (trivialLocalRep4 v) (cartanOperator v ell) w =
      (((sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset.card : ℕ) : ℂ) • w := by
  rw [localHeckeAction_cartan4]
  apply Subtype.ext
  change (∑ _c ∈ (sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset,
    w.val) = _
  simp [smul_eq_mul]

private lemma sphericalEvaluationEquiv_eq_valueAt4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (w : UnramifiedSphericalSpace v α) :
    sphericalEvaluationEquiv v α w = UnramifiedSphericalSpace.valueAt v α w 1 := rfl

private lemma principalHeckeAction_cartan_op4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (ell : AscendingWeight 4) :
    principalHeckeAction v α (cartanOperator v ell) =
      sphericalHeckeOperator (V := UnramifiedPrincipalSeriesSpace v α) v
        (uniformizerDiagonal v ell.val) (unramifiedPrincipalSeries v α) :=
  cartanHeckeAction_eq (V := UnramifiedPrincipalSeriesSpace v α) v
    (uniformizerDiagonal v ell.val) (unramifiedPrincipalSeries v α)

private lemma principalHeckeAction_cartan_valueAt4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (ell : AscendingWeight 4) :
    UnramifiedSphericalSpace.valueAt v α
      (principalHeckeAction v α (cartanOperator v ell)
        (normalizedSphericalVector v α)) 1 =
      sphericalDoubleCosetValue v (uniformizerDiagonal v ell.val) α
        (normalizedSphericalVector v α) 1 := by
  have hop := congrArg
    (fun T : Module.End ℂ (UnramifiedSphericalSpace v α) =>
      UnramifiedSphericalSpace.valueAt v α (T (normalizedSphericalVector v α)) 1)
    (principalHeckeAction_cartan_op4 v α ell)
  exact hop.trans (sphericalHeckeOperator_valueAt v (uniformizerDiagonal v ell.val) α
    (normalizedSphericalVector v α) 1)

private lemma principalHeckeAction_valueAt_one4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (t : LocalHecke 4 v) :
    UnramifiedSphericalSpace.valueAt v α
      (principalHeckeAction v α t (normalizedSphericalVector v α)) 1 =
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake 3 v t) := by
  rw [← sphericalEvaluationEquiv_eq_valueAt4]
  have heig := congrArg (sphericalEvaluationEquiv v α)
    (finitePlaceNormalizedSatake_eigenvalue 3 v α t (normalizedSphericalVector v α))
  have hf1 : sphericalEvaluationEquiv v α (normalizedSphericalVector v α) = 1 :=
    (sphericalEvaluationEquiv v α).apply_symm_apply 1
  rw [map_smul, hf1, smul_eq_mul, mul_one] at heig
  exact heig

private lemma cartanOperator_doubleCosetValue_eq_satake_eval
    (v : FinPlace ℚ) (α : Fin 4 → ℂˣ) (ell : AscendingWeight 4) :
    sphericalDoubleCosetValue v (uniformizerDiagonal v ell.val) α
      (normalizedSphericalVector v α) 1 =
    evaluateSymmetricLaurent α
      (finitePlaceNormalizedSatake 3 v (cartanOperator v ell)) :=
  (principalHeckeAction_cartan_valueAt4 v α ell).symm.trans
    (principalHeckeAction_valueAt_one4 v α (cartanOperator v ell))

private lemma trivialInducing4_cartan_eigenvalue (v : FinPlace ℚ) (ell : AscendingWeight 4) :
    evaluateSymmetricLaurent (trivialInducing4 v)
      (finitePlaceNormalizedSatake 3 v (cartanOperator v ell)) =
      (((sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset.card : ℕ) : ℂ) := by
  rw [← cartanOperator_doubleCosetValue_eq_satake_eval]
  unfold sphericalDoubleCosetValue
  simp_rw [normalizedSphericalVector_trivialInducing4_eq_one, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma eval_satake_detShell4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ) (k : ℕ) :
    evaluateSymmetricLaurent α
      (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k)) =
    ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) *
      ∑ ell ∈ detShellCartanWeights4 k,
        evaluateSymmetricLaurent α
          (finitePlaceNormalizedSatake 3 v (cartanOperator v ell)) := by
  let φ : LocalHecke 4 v →ₐ[ℂ] ℂ :=
    (evaluateSymmetricLaurent α).comp (finitePlaceNormalizedSatake 3 v).toAlgHom
  change φ (detShellHeckeOperator4 v k) = _
  unfold detShellHeckeOperator4 detShellIndicatorHecke4
  rw [AlgHom.map_smul_of_tower, _root_.map_sum, smul_eq_mul]
  rfl

lemma localTrivialTrace4_detShell_eq_satake_eval (v : FinPlace ℚ) (k : ℕ) :
    localTrivialTrace4 v (detShellHeckeOperator4 v k) =
      evaluateSymmetricLaurent (trivialInducing4 v)
        (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k)) := by
  let c_norm : ℂ := (((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)
  let S : ℂ := c_norm * ∑ ell ∈ detShellCartanWeights4 k,
    (((sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset.card : ℕ) : ℂ)
  have hTr : localTrivialTrace4 v (detShellHeckeOperator4 v k) = S := by
    unfold localTrivialTrace4
    refine trace_of_linearEquiv_complex (trivialSphericalEquiv4 v) _ S fun w => ?_
    unfold detShellHeckeOperator4 detShellIndicatorHecke4
    rw [AlgHom.map_smul_of_tower, _root_.map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [trivialLocalRep4_cartan_action, ← Finset.sum_smul, smul_smul]
    rfl
  rw [hTr, eval_satake_detShell4]
  dsimp only [S, c_norm]
  congr 1
  exact Finset.sum_congr rfl fun ell _ => (trivialInducing4_cartan_eigenvalue v ell).symm

/-! ## 3. Power-Series Coefficient Uniqueness, `hsymm` Generating Series, and Satake Identity -/

/-- If two complex power series `∑ c_k z^k` and `∑ d_k z^k` both converge to the same sum along a
sequence `z_m > 0` tending to `0`, then `c_k = d_k` for every `k : ℕ`. -/
private lemma powerSeries_coeff_eq_of_seq
    (c d : ℕ → ℂ) (z : ℕ → ℝ) (hz_pos : ∀ m, 0 < z m)
    (hz_tendsto : Tendsto z atTop (𝓝 0))
    (hsum_eq : ∀ m, ∃ S : ℂ,
      HasSum (fun k : ℕ => c k * ((z m : ℝ) : ℂ) ^ k) S ∧
      HasSum (fun k : ℕ => d k * ((z m : ℝ) : ℂ) ^ k) S) :
    ∀ k : ℕ, c k = d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let δ : ℕ → ℂ := fun n => c n - d n
    suffices hδ : δ k = 0 from sub_eq_zero.mp hδ
    have hsum_δ (m : ℕ) : HasSum (fun n : ℕ => δ n * ((z m : ℝ) : ℂ) ^ n) 0 := by
      obtain ⟨S, hc, hd⟩ := hsum_eq m
      simpa only [δ, sub_mul, sub_self] using hc.sub hd
    -- Fix `m₀` so `z m₀ > 0` gives summability of `‖δ (k + 1 + n)‖ * (z m₀)^n`
    have htail_summable : Summable (fun n : ℕ => ‖δ (k + 1 + n)‖ * (z 0) ^ n) := by
      have h1 : Summable (fun n : ℕ => ‖δ n * ((z 0 : ℝ) : ℂ) ^ n‖) :=
        (hsum_δ 0).summable.norm
      have h2 : Summable (fun n : ℕ => ‖δ (n + (k + 1)) * ((z 0 : ℝ) : ℂ) ^ (n + (k + 1))‖) :=
        (summable_nat_add_iff (k + 1)).mpr h1
      have hz0_ne : (z 0) ^ (k + 1) ≠ 0 := pow_ne_zero _ (hz_pos 0).ne'
      have h3 := h2.mul_right ((z 0) ^ (k + 1))⁻¹
      refine h3.congr fun n => ?_
      rw [show n + (k + 1) = k + 1 + n by omega, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (hz_pos 0).le, pow_add]
      field_simp [hz0_ne]
    -- For every `m` with `z m ≤ z 0`, `‖δ k‖ ≤ z m * ∑' n, ‖δ (k + 1 + n)‖ * (z 0)^n`
    have hbound : ∀ᶠ m in atTop,
        ‖δ k‖ ≤ z m * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n) := by
      filter_upwards [hz_tendsto.eventually (gt_mem_nhds (hz_pos 0))] with m hzm_lt
      have h1 := (hasSum_nat_add_iff' (k + 1)).mpr (hsum_δ m)
      have hinit : (∑ i ∈ Finset.range (k + 1), δ i * ((z m : ℝ) : ℂ) ^ i) =
          δ k * ((z m : ℝ) : ℂ) ^ k := by
        rw [Finset.sum_range_succ]
        have hprev : (∑ i ∈ Finset.range k, δ i * ((z m : ℝ) : ℂ) ^ i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hci := ih i (Finset.mem_range.mp hi)
          simp [δ, hci]
        rw [hprev, zero_add]
      rw [hinit, zero_sub] at h1
      have heq_neg : δ k * ((z m : ℝ) : ℂ) ^ k =
          -(∑' n : ℕ, δ (n + (k + 1)) * ((z m : ℝ) : ℂ) ^ (n + (k + 1))) :=
        neg_eq_iff_eq_neg.mp h1.tsum_eq.symm
      have hsum_m : Summable (fun n : ℕ => ‖δ (n + (k + 1)) * ((z m : ℝ) : ℂ) ^ (n + (k + 1))‖) :=
        h1.summable.norm
      have hnorm_eq : ‖δ k‖ * (z m) ^ k ≤
          (z m) ^ (k + 1) * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n) := by
        have lhs_eq : ‖δ k‖ * (z m) ^ k = ‖δ k * ((z m : ℝ) : ℂ) ^ k‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hz_pos m).le]
        rw [lhs_eq, heq_neg, norm_neg]
        refine (norm_tsum_le_tsum_norm hsum_m).trans ?_
        have hdom : ∀ n : ℕ,
            ‖δ (n + (k + 1)) * ((z m : ℝ) : ℂ) ^ (n + (k + 1))‖ ≤
              (z m) ^ (k + 1) * (‖δ (k + 1 + n)‖ * (z 0) ^ n) := by
          intro n
          rw [show n + (k + 1) = k + 1 + n by omega, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (hz_pos m).le, pow_add, ← mul_assoc,
              mul_comm ‖δ (k + 1 + n)‖ ((z m) ^ (k + 1)), mul_assoc]
          have hpow_le : (z m) ^ n ≤ (z 0) ^ n :=
            pow_le_pow_left₀ (hz_pos m).le hzm_lt.le n
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _))
            (pow_nonneg (hz_pos m).le _)
        exact (Summable.tsum_le_tsum hdom hsum_m
          (htail_summable.mul_left ((z m) ^ (k + 1)))).trans_eq tsum_mul_left
      have hzk_pos : 0 < (z m) ^ k := pow_pos (hz_pos m) k
      have hmul : ‖δ k‖ * (z m) ^ k ≤
          (z m * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n)) * (z m) ^ k := by
        calc ‖δ k‖ * (z m) ^ k
            ≤ (z m) ^ (k + 1) * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n) := hnorm_eq
          _ = (z m * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n)) * (z m) ^ k := by
              rw [pow_succ]; ring
      exact le_of_mul_le_mul_right hmul hzk_pos
    have hlim0 : Tendsto (fun m => z m * (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n))
        atTop (𝓝 0) := by
      simpa using hz_tendsto.mul_const (∑' n : ℕ, ‖δ (k + 1 + n)‖ * (z 0) ^ n)
    have hle0 : ‖δ k‖ ≤ 0 := ge_of_tendsto hlim0 hbound
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- A univariate polynomial over `ℂ` vanishing on all nonzero complex units is zero. -/
private lemma poly_eq_zero_of_eval_units (P : ℂ[X]) (hP : ∀ u : ℂˣ, P.eval (u : ℂ) = 0) :
    P = 0 := by
  by_contra hne
  have hcard : ∀ m : ℕ, ((Finset.range m).image (fun n : ℕ => ((n + 1 : ℕ) : ℂ))) ⊆
      P.roots.toFinset := by
    intro m x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact hP (Units.mk0 ((n + 1 : ℕ) : ℂ) hne0)
  have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := fun a b h =>
    Nat.succ.inj (Nat.cast_injective h)
  have hle := Finset.card_le_card (hcard (P.roots.toFinset.card + 1))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  omega

/-- A multivariate polynomial in `Fin n` variables over `ℂ` vanishing on all `(ℂˣ)^n` is zero. -/
private lemma mvPoly_eq_zero_of_eval_units :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      (∀ α : Fin n → ℂˣ, MvPolynomial.eval (fun i => (α i : ℂ)) P = 0) → P = 0
  | 0, P, hP => by
    let α0 : Fin 0 → ℂˣ := fun _ => 1
    have hC : P = MvPolynomial.C (MvPolynomial.eval (fun i => (α0 i : ℂ)) P) := by
      refine MvPolynomial.induction_on' P (fun s c => ?_) (fun p q hp hq => ?_)
      · rw [Subsingleton.elim s 0]
        simp
      · rw [map_add, map_add, ← hp, ← hq]
    rw [hC, hP α0, map_zero]
  | n + 1, P, hP => by
    let e := MvPolynomial.finSuccEquiv ℂ n
    apply e.injective
    rw [map_zero]
    apply Polynomial.ext
    intro d
    rw [Polynomial.coeff_zero]
    apply mvPoly_eq_zero_of_eval_units n
    intro β
    let Q : ℂ[X] := Polynomial.map (MvPolynomial.eval (fun i => (β i : ℂ))) (e P)
    have hQ0 : Q = 0 := by
      apply poly_eq_zero_of_eval_units
      intro u
      have hev : Q.eval (u : ℂ) =
          MvPolynomial.eval (Fin.cons (u : ℂ) (fun i => (β i : ℂ))) P := by
        dsimp [Q, e]
        exact (MvPolynomial.eval_eq_eval_mv_eval' (fun i => (β i : ℂ)) (u : ℂ) P).symm
      have hα : (Fin.cons (u : ℂ) (fun i => (β i : ℂ))) =
          (fun i : Fin (n + 1) => (((@Fin.cons n (fun _ => ℂˣ) u β) i : ℂˣ) : ℂ)) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [hev, hα, hP (@Fin.cons n (fun _ => ℂˣ) u β)]
    have hd := congrArg (fun R : ℂ[X] => R.coeff d) hQ0
    simpa [Q, MvPolynomial.coeff_eval_eq_eval_coeff] using hd

private lemma mvPoly_eq_zero_of_aeval_units (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hP : ∀ α : Fin n → ℂˣ, MvPolynomial.aeval (fun i => (α i : ℂ)) P = 0) : P = 0 := by
  apply mvPoly_eq_zero_of_eval_units n P
  intro α
  have haeval : MvPolynomial.eval (fun i => (α i : ℂ)) P =
      MvPolynomial.aeval (fun i => (α i : ℂ)) P := by simp
  rw [haeval, hP α]

/-- If two elements of `SymmetricLaurent 4` have equal `evaluateSymmetricLaurent α` at every
`α : Fin 4 → ℂˣ`, they are equal. -/
private lemma symmetricLaurent4_ext_eval (f g : SymmetricLaurent 4)
    (h : ∀ α : Fin 4 → ℂˣ, evaluateSymmetricLaurent α f = evaluateSymmetricLaurent α g) :
    f = g := by
  suffices h0 : f - g = 0 from sub_eq_zero.mp h0
  obtain ⟨m, p, hp⟩ := symmetricLaurent_clear (f - g)
  have hp_zero : p.1 = 0 := by
    apply mvPoly_eq_zero_of_aeval_units 4
    intro α
    have hev : MvPolynomial.aeval (fun i => (α i : ℂ)) p.1 =
        evaluateSymmetricLaurent α (symmetricPolynomialToLaurent 4 p) :=
      (evaluateLaurent_polynomial α p.1).symm
    rw [hev, hp, map_mul, map_sub, h α, sub_self, mul_zero]
  have hL0 : uniformLaurent 4 (m : ℤ) * (f - g) = 0 := by
    rw [← hp]
    have hp' : p = 0 := Subtype.ext hp_zero
    rw [hp', map_zero]
  calc f - g
      = uniformLaurent 4 (-(m : ℤ)) * (uniformLaurent 4 (m : ℤ) * (f - g)) := by
          rw [← mul_assoc, ← uniformLaurent_add, neg_add_cancel, uniformLaurent_zero, one_mul]
    _ = 0 := by rw [hL0, mul_zero]

/-- Multiplicity bijection between `Sym (Fin 4) k` and degree-`k` exponent tuples `Fin 4 → ℕ`. -/
private def symCountsEquiv4 (k : ℕ) :
    Sym (Fin 4) k ≃ {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k} where
  toFun s := ⟨fun i => Multiset.count i s.1, by
    have hsum : (∑ i : Fin 4, Multiset.count i s.1) = s.1.card := by
      have h1 : s.1 = ∑ i : Fin 4, Multiset.replicate (Multiset.count i s.1) i :=
        Multiset.ext.mpr fun j => by
          simp [Multiset.count_sum', Multiset.count_replicate]
      conv_rhs => rw [h1]
      simp
    exact hsum.trans s.2⟩
  invFun d := ⟨∑ i : Fin 4, Multiset.replicate (d.1 i) i, by
    simp [d.2]⟩
  left_inv s := Subtype.ext (Multiset.ext.mpr fun j => by
    simp [Multiset.count_sum', Multiset.count_replicate])
  right_inv d := Subtype.ext (funext fun j => by
    simp [Multiset.count_sum', Multiset.count_replicate])

private lemma eval_hsymmLaurent4_eq_sum (α : Fin 4 → ℂˣ) (k : ℕ) :
    evaluateSymmetricLaurent α (hsymmLaurent4 k) =
      ∑ s : Sym (Fin 4) k,
        ∏ i : Fin 4, (α i : ℂ) ^ (Multiset.count i s.1) := by
  change evaluateLaurent α (polynomialToLaurent 4 (MvPolynomial.hsymm (Fin 4) ℂ k)) = _
  rw [evaluateLaurent_polynomial, MvPolynomial.hsymm, _root_.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : s.1 = ∑ i : Fin 4, Multiset.replicate (Multiset.count i s.1) i :=
    Multiset.ext.mpr fun j => by simp [Multiset.count_sum', Multiset.count_replicate]
  conv_lhs => rw [hs]
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  simp [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, mul_assoc]

private lemma eval_hsymmLaurent4_eq_sum_counts (α : Fin 4 → ℂˣ) (k : ℕ) :
    let _ : Fintype {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k} :=
      Fintype.ofEquiv (Sym (Fin 4) k) (symCountsEquiv4 k)
    evaluateSymmetricLaurent α (hsymmLaurent4 k) =
      ∑ d : {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k},
        ∏ i : Fin 4, (α i : ℂ) ^ (d.1 i) := by
  let _ : Fintype {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k} :=
    Fintype.ofEquiv (Sym (Fin 4) k) (symCountsEquiv4 k)
  rw [eval_hsymmLaurent4_eq_sum]
  exact Fintype.sum_equiv (symCountsEquiv4 k) _ _ fun _ => rfl

/-- 1D finite geometric convolution `B k = ∑_{j=0}^k A j * c^{k - j}`, avoiding multi-index
infinite-product typeclass overhead under `Statement.lean` imports. -/
private def geomConvolve (A : ℕ → ℂ) (c : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), A j * c ^ (k - j)

private lemma geomConvolve_zero (A : ℕ → ℂ) (c : ℂ) :
    geomConvolve A c 0 = A 0 := by
  simp [geomConvolve]

private lemma geomConvolve_recurrence (A : ℕ → ℂ) (c : ℂ) (k : ℕ) :
    geomConvolve A c (k + 1) - c * geomConvolve A c k = A (k + 1) := by
  unfold geomConvolve
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  have hsum_eq :
      (∑ j ∈ Finset.range (k + 1), A j * c ^ (k + 1 - j)) =
      ∑ j ∈ Finset.range (k + 1), c * (A j * c ^ (k - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [hsum_eq]
  ring

private lemma geomConvolve_norm_bound (A : ℕ → ℂ) (c z : ℂ) (r : ℝ) (m : ℕ)
    (hr_nn : 0 ≤ r) (hcz : ‖c * z‖ ≤ r)
    (hA_bdd : ∀ k : ℕ, ‖A k * z ^ k‖ ≤ ((Nat.choose (k + m) m : ℕ) : ℝ) * r ^ k) :
    ∀ k : ℕ, ‖geomConvolve A c k * z ^ k‖ ≤
      ((Nat.choose (k + (m + 1)) (m + 1) : ℕ) : ℝ) * r ^ k := by
  intro k
  unfold geomConvolve
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖A j * c ^ (k - j) * z ^ k‖ ≤ ((Nat.choose (j + m) m : ℕ) : ℝ) * r ^ k := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : A j * c ^ (k - j) * z ^ k = (A j * z ^ j) * (c * z) ^ (k - j) := by
      have hzj : z ^ k = z ^ j * z ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      rw [hzj, mul_pow]
      ring
    rw [hsplit, norm_mul, norm_pow]
    calc ‖A j * z ^ j‖ * ‖c * z‖ ^ (k - j)
        ≤ (((Nat.choose (j + m) m : ℕ) : ℝ) * r ^ j) * r ^ (k - j) :=
          mul_le_mul (hA_bdd j) (pow_le_pow_left₀ (norm_nonneg _) hcz _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = ((Nat.choose (j + m) m : ℕ) : ℝ) * r ^ k := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose k m]
  exact le_of_eq (by rw [Nat.add_assoc])

private lemma hasSum_geomConvolve (A : ℕ → ℂ) (c z S_A : ℂ) (r : ℝ) (m : ℕ)
    (hr_nn : 0 ≤ r) (hr_lt1 : r < 1) (hcz : ‖c * z‖ ≤ r)
    (hA0 : A 0 = 1)
    (hA_bdd : ∀ k : ℕ, ‖A k * z ^ k‖ ≤ ((Nat.choose (k + m) m : ℕ) : ℝ) * r ^ k)
    (hSumA : HasSum (fun k : ℕ => A k * z ^ k) S_A) :
    HasSum (fun k : ℕ => geomConvolve A c k * z ^ k) (S_A * (1 - c * z)⁻¹) := by
  have hB_bdd := geomConvolve_norm_bound A c z r m hr_nn hcz hA_bdd
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hdom : Summable (fun k : ℕ => ((Nat.choose (k + (m + 1)) (m + 1) : ℕ) : ℝ) * r ^ k) :=
    summable_choose_mul_geometric_of_norm_lt_one (m + 1) hr_norm
  have hSumB_summable : Summable (fun k : ℕ => geomConvolve A c k * z ^ k) :=
    Summable.of_norm_bounded hdom hB_bdd
  let S_B : ℂ := ∑' k : ℕ, geomConvolve A c k * z ^ k
  have hSB : HasSum (fun k : ℕ => geomConvolve A c k * z ^ k) S_B := hSumB_summable.hasSum
  have hB0 : geomConvolve A c 0 = 1 := (geomConvolve_zero A c).trans hA0
  have hSB_shift : HasSum (fun k : ℕ => geomConvolve A c (k + 1) * z ^ (k + 1)) (S_B - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hSB
    simpa [Finset.sum_range_one, hB0] using h1
  have hSB_mul : HasSum (fun k : ℕ => (c * geomConvolve A c k) * z ^ (k + 1)) ((c * z) * S_B) :=
    (hSB.mul_left (c * z)).congr_fun fun k => by rw [pow_succ]; ring
  have hSA_shift : HasSum (fun k : ℕ => A (k + 1) * z ^ (k + 1)) (S_A - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hSumA
    simpa [Finset.sum_range_one, hA0] using h1
  have hsub := hSB_shift.sub hSB_mul
  have heq_fun :
      (fun k : ℕ => geomConvolve A c (k + 1) * z ^ (k + 1) -
        (c * geomConvolve A c k) * z ^ (k + 1)) =
      (fun k : ℕ => A (k + 1) * z ^ (k + 1)) := by
    funext k
    rw [← sub_mul, geomConvolve_recurrence]
  rw [heq_fun] at hsub
  have hEq : (S_B - 1) - (c * z) * S_B = S_A - 1 := hsub.unique hSA_shift
  have h1mcz_ne : 1 - c * z ≠ 0 := by
    intro h0
    have h1 : c * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm1 : (1 : ℝ) ≤ r := by simpa [h1] using hcz
    linarith
  have hSB_val : S_B = S_A * (1 - c * z)⁻¹ := by
    have hlin : S_B * (1 - c * z) = S_A := by linear_combination hEq
    rw [← hlin, mul_inv_cancel_right₀ h1mcz_ne]
  rwa [← hSB_val]

private lemma sigma3_fin_ext {k : ℕ}
    {u v : Σ j₃ : Fin (k + 1), Σ j₂ : Fin (j₃.1 + 1), Fin (j₂.1 + 1)}
    (h3 : u.1.1 = v.1.1) (h2 : u.2.1.1 = v.2.1.1) (h1 : u.2.2.1 = v.2.2.1) :
    u = v := by
  rcases u with ⟨⟨u3, hu3⟩, ⟨⟨u2, hu2⟩, ⟨u1, hu1⟩⟩⟩
  rcases v with ⟨⟨v3, hv3⟩, ⟨⟨v2, hv2⟩, ⟨v1, hv1⟩⟩⟩
  dsimp only [] at h3 h2 h1
  subst h3; subst h2; subst h1
  rfl

private def partialPrefixEquiv4 (k : ℕ) :
    {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k} ≃
      (Σ j₃ : Fin (k + 1), Σ j₂ : Fin (j₃.1 + 1), Fin (j₂.1 + 1)) where
  toFun d :=
    have hd : d.1 0 + d.1 1 + d.1 2 + d.1 3 = k := by
      simpa [Fin.sum_univ_four, add_assoc] using d.2
    ⟨⟨d.1 0 + d.1 1 + d.1 2, by omega⟩,
     ⟨⟨d.1 0 + d.1 1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩,
      ⟨d.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩⟩
  invFun t :=
    ⟨![t.2.2.1, t.2.1.1 - t.2.2.1, t.1.1 - t.2.1.1, k - t.1.1], by
      have hv (a b c e : ℕ) :
          (![a, b, c, e] 0) + (![a, b, c, e] 1) + (![a, b, c, e] 2) + (![a, b, c, e] 3) =
            a + b + c + e := rfl
      rw [Fin.sum_univ_four, hv]
      have h1 := t.1.2
      have h2 := t.2.1.2
      have h3 := t.2.2.2
      omega⟩
  left_inv d := by
    have hd : d.1 0 + d.1 1 + d.1 2 + d.1 3 = k := by
      simpa [Fin.sum_univ_four, add_assoc] using d.2
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change d.1 0 + d.1 1 - d.1 0 = d.1 1; omega
    · change d.1 0 + d.1 1 + d.1 2 - (d.1 0 + d.1 1) = d.1 2; omega
    · change k - (d.1 0 + d.1 1 + d.1 2) = d.1 3; omega
  right_inv := fun ⟨⟨j₃, hj₃⟩, ⟨⟨j₂, hj₂⟩, ⟨j₁, hj₁⟩⟩⟩ => by
    dsimp only [] at hj₁ hj₂
    have hv0 (a b c e : ℕ) : (![a, b, c, e] : Fin 4 → ℕ) 0 = a := rfl
    have hv1 (a b c e : ℕ) : (![a, b, c, e] : Fin 4 → ℕ) 1 = b := rfl
    have hv2 (a b c e : ℕ) : (![a, b, c, e] : Fin 4 → ℕ) 2 = c := rfl
    apply sigma3_fin_ext
    · dsimp only []; rw [hv0, hv1, hv2]; omega
    · dsimp only []; rw [hv0, hv1]; omega
    · dsimp only []; rw [hv0]

private lemma eval_hsymmLaurent4_eq_geomConvolve (α : Fin 4 → ℂˣ) (k : ℕ) :
    evaluateSymmetricLaurent α (hsymmLaurent4 k) =
      geomConvolve
        (geomConvolve
          (geomConvolve (fun n => (α 0 : ℂ) ^ n) (α 1 : ℂ))
          (α 2 : ℂ))
        (α 3 : ℂ) k := by
  let _ : Fintype {d : Fin 4 → ℕ // ∑ i : Fin 4, d i = k} :=
    Fintype.ofEquiv (Sym (Fin 4) k) (symCountsEquiv4 k)
  rw [eval_hsymmLaurent4_eq_sum_counts]
  rw [Fintype.sum_equiv (partialPrefixEquiv4 k) _
    (fun t : (Σ j₃ : Fin (k + 1), Σ j₂ : Fin (j₃.1 + 1), Fin (j₂.1 + 1)) =>
      (((α 0 : ℂ) ^ t.2.2.1 * (α 1 : ℂ) ^ (t.2.1.1 - t.2.2.1)) *
        (α 2 : ℂ) ^ (t.1.1 - t.2.1.1)) * (α 3 : ℂ) ^ (k - t.1.1))
    (fun d => by
      rw [Fin.prod_univ_four]
      dsimp [partialPrefixEquiv4]
      rw [show d.1 0 + d.1 1 - d.1 0 = d.1 1 by omega,
          show d.1 0 + d.1 1 + d.1 2 - (d.1 0 + d.1 1) = d.1 2 by omega,
          show k - (d.1 0 + d.1 1 + d.1 2) = d.1 3 by
            have hd : d.1 0 + d.1 1 + d.1 2 + d.1 3 = k := by
              simpa [Fin.sum_univ_four, add_assoc] using d.2
            omega])]
  change (∑ t : (Σ j₃ : Fin (k + 1), Σ j₂ : Fin (j₃.1 + 1), Fin (j₂.1 + 1)), _) = _
  rw [Fintype.sum_sigma]
  dsimp only []
  unfold geomConvolve
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j₃ _ => ?_
  rw [Fintype.sum_sigma]
  dsimp only []
  simp_rw [← Finset.sum_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]

/-- Generating power series of `evaluateSymmetricLaurent α (hsymmLaurent4 k)` on the open
convergence polydisc `∀ i, ‖(α i : ℂ) * z‖ < 1`. -/
lemma hasSum_eval_hsymmLaurent4 (α : Fin 4 → ℂˣ) (z : ℂ)
    (hz : ∀ i : Fin 4, ‖(α i : ℂ) * z‖ < 1) :
    HasSum (fun k : ℕ => evaluateSymmetricLaurent α (hsymmLaurent4 k) * z ^ k)
      (∏ i : Fin 4, (1 - (α i : ℂ) * z)⁻¹) := by
  let m01 : ℝ := max ‖(α 0 : ℂ) * z‖ ‖(α 1 : ℂ) * z‖
  let m23 : ℝ := max ‖(α 2 : ℂ) * z‖ ‖(α 3 : ℂ) * z‖
  let m_all : ℝ := max m01 m23
  have hm_lt1 : m_all < 1 :=
    max_lt (max_lt (hz 0) (hz 1)) (max_lt (hz 2) (hz 3))
  have hm_nn : 0 ≤ m_all :=
    (norm_nonneg ((α 0 : ℂ) * z)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hi_le (i : Fin 4) : ‖(α i : ℂ) * z‖ ≤ m_all := by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let H₁ : ℕ → ℂ := fun k => (α 0 : ℂ) ^ k
  let H₂ : ℕ → ℂ := geomConvolve H₁ (α 1 : ℂ)
  let H₃ : ℕ → ℂ := geomConvolve H₂ (α 2 : ℂ)
  let H₄ : ℕ → ℂ := geomConvolve H₃ (α 3 : ℂ)
  have hH₁_bdd (k : ℕ) : ‖H₁ k * z ^ k‖ ≤ ((Nat.choose (k + 0) 0 : ℕ) : ℝ) * m_all ^ k := by
    dsimp [H₁]
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, ← mul_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hi_le 0) k
  have hSum₁ : HasSum (fun k : ℕ => H₁ k * z ^ k) (1 - (α 0 : ℂ) * z)⁻¹ := by
    refine (hasSum_geometric_of_norm_lt_one (hz 0)).congr_fun fun k => ?_
    dsimp [H₁]; rw [mul_pow]
  have hSum₂ := hasSum_geomConvolve H₁ (α 1 : ℂ) z _ m_all 0 hm_nn hm_lt1 (hi_le 1) rfl hH₁_bdd hSum₁
  have hH₂_bdd := geomConvolve_norm_bound H₁ (α 1 : ℂ) z m_all 0 hm_nn (hi_le 1) hH₁_bdd
  have hSum₃ := hasSum_geomConvolve H₂ (α 2 : ℂ) z _ m_all 1 hm_nn hm_lt1 (hi_le 2)
    (geomConvolve_zero H₁ (α 1 : ℂ)) hH₂_bdd hSum₂
  have hH₃_bdd := geomConvolve_norm_bound H₂ (α 2 : ℂ) z m_all 1 hm_nn (hi_le 2) hH₂_bdd
  have hH₃0 : H₃ 0 = 1 := (geomConvolve_zero H₂ (α 2 : ℂ)).trans (geomConvolve_zero H₁ (α 1 : ℂ))
  have hSum₄ := hasSum_geomConvolve H₃ (α 3 : ℂ) z _ m_all 2 hm_nn hm_lt1 (hi_le 3)
    hH₃0 hH₃_bdd hSum₃
  have hprod : (((1 - (α 0 : ℂ) * z)⁻¹ * (1 - (α 1 : ℂ) * z)⁻¹) *
      (1 - (α 2 : ℂ) * z)⁻¹) * (1 - (α 3 : ℂ) * z)⁻¹ =
      ∏ i : Fin 4, (1 - (α i : ℂ) * z)⁻¹ := by
    rw [Fin.prod_univ_four]
  rw [hprod] at hSum₄
  refine hSum₄.congr_fun fun k => ?_
  rw [eval_hsymmLaurent4_eq_geomConvolve]

/-! ## 4. Double-Coset Partition of `GodementJacquet.vectorZeta` and Satake Image `= hsymmLaurent4` -/

private def leftCosetSet4 (v : FinPlace ℚ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) : Set (FinitePlaceGL 4 v) :=
  (QuotientGroup.mk (s := Hyperspecial 4 v)) ⁻¹' {c}

private lemma leftCosetSet4_eq_preimage_mul (v : FinPlace ℚ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) :
    leftCosetSet4 v c =
      ((Quotient.out c)⁻¹ * ·) ⁻¹' (Hyperspecial 4 v : Set (FinitePlaceGL 4 v)) := by
  ext g
  simp only [leftCosetSet4, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
  conv_lhs => rw [← QuotientGroup.out_eq' c, eq_comm]
  exact QuotientGroup.eq (s := Hyperspecial 4 v)

private lemma mem_leftCosetSet4_decomp (v : FinPlace ℚ)
    {c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v} {g : FinitePlaceGL 4 v}
    (hg : g ∈ leftCosetSet4 v c) :
    ∃ k : Hyperspecial 4 v, g = Quotient.out c * k.val := by
  rw [leftCosetSet4_eq_preimage_mul] at hg
  exact ⟨⟨(Quotient.out c)⁻¹ * g, hg⟩, (mul_inv_cancel_left (Quotient.out c) g).symm⟩

private lemma leftCosetSet4_measurable (v : FinPlace ℚ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) :
    MeasurableSet (leftCosetSet4 v c) := by
  rw [leftCosetSet4_eq_preimage_mul]
  exact (finitePlaceIntegralSubgroup_isOpen 4 v).measurableSet.preimage
    (measurable_const_mul (Quotient.out c)⁻¹)

private lemma leftCosetSet4_unitMass (v : FinPlace ℚ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) :
    RankinSelberg.finitePlaceSphericalHaar 4 v (leftCosetSet4 v c) = 1 := by
  rw [leftCosetSet4_eq_preimage_mul, measure_preimage_mul]
  exact RankinSelberg.finitePlaceSphericalHaar_unitMass v

private def doubleCosetSet4 (v : FinPlace ℚ) (ell : AscendingWeight 4) :
    Set (FinitePlaceGL 4 v) :=
  {g | CompactOpenHecke.doubleOfCoset (Hyperspecial 4 v) (QuotientGroup.mk g) =
    cartanDoubleCoset v ell}

private lemma doubleCosetSet4_eq_biUnion (v : FinPlace ℚ) (ell : AscendingWeight 4) :
    doubleCosetSet4 v ell =
      ⋃ c : (sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset,
        leftCosetSet4 v c.1 := by
  ext g
  simp only [doubleCosetSet4, Set.mem_ofPred_eq, Set.mem_iUnion, leftCosetSet4,
    Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
  constructor
  · intro hg
    have hmem : QuotientGroup.mk (s := Hyperspecial 4 v) g ∈
        sphericalCosetSupport v (uniformizerDiagonal v ell.val) :=
      (CompactOpenHecke.doubleOfCoset_eq_iff (Hyperspecial 4 v)
        (QuotientGroup.mk g) (uniformizerDiagonal v ell.val)).mp hg
    exact ⟨QuotientGroup.mk g, (sphericalCosetSupport_finite v _).mem_toFinset.mpr hmem, rfl⟩
  · rintro ⟨c, hc, hgc⟩
    rw [hgc]
    exact (CompactOpenHecke.doubleOfCoset_eq_iff (Hyperspecial 4 v) c
      (uniformizerDiagonal v ell.val)).mpr ((sphericalCosetSupport_finite v _).mem_toFinset.mp hc)

private lemma doubleCosetSet4_measurable (v : FinPlace ℚ) (ell : AscendingWeight 4) :
    MeasurableSet (doubleCosetSet4 v ell) := by
  rw [doubleCosetSet4_eq_biUnion]
  exact MeasurableSet.iUnion fun c => leftCosetSet4_measurable v c.1

private lemma mem_doubleCosetSet4_decomp (v : FinPlace ℚ) {ell : AscendingWeight 4}
    {g : FinitePlaceGL 4 v} (hg : g ∈ doubleCosetSet4 v ell) :
    ∃ U V : Hyperspecial 4 v, g = U.val * uniformizerDiagonal v ell.val * V.val := by
  change DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) g =
    DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) (uniformizerDiagonal v ell.val) at hg
  obtain ⟨u, hu, w, hw, heq⟩ := DoubleCoset.eq.mp hg
  exact ⟨⟨u⁻¹, (Hyperspecial 4 v).inv_mem hu⟩, ⟨w⁻¹, (Hyperspecial 4 v).inv_mem hw⟩, by
    calc g = u⁻¹ * (u * g * w) * w⁻¹ := by simp [mul_assoc]
      _ = u⁻¹ * uniformizerDiagonal v ell.val * w⁻¹ := by rw [← heq]⟩

private lemma mem_integralMatrixTest_mul_right4 (v : FinPlace ℚ)
    (g : FinitePlaceGL 4 v) (k : Hyperspecial 4 v) :
    g * k.val ∈ GodementJacquet.integralMatrixTest v ↔
      g ∈ GodementJacquet.integralMatrixTest v := by
  let O := (Place.fin v).subring.matrix (n := Fin 4)
  have hk : k.val.val ∈ O := Minuscule.hasIntegralEntries_of_integralGroup v k
  have hki : k⁻¹.val.val ∈ O := Minuscule.hasIntegralEntries_of_integralGroup v k⁻¹
  change (g * k.val).val ∈ O ↔ g.val ∈ O
  constructor
  · intro hg
    have h := O.mul_mem hg hki
    have hmul : (g * k.val) * (k⁻¹).val = g := mul_inv_cancel_right g k.val
    change ((g * k.val) * (k⁻¹).val).val ∈ O at h
    rwa [hmul] at h
  · intro hg
    exact O.mul_mem hg hk

private lemma uniformizerDiagonal_mem_integralMatrixTest_iff4 (v : FinPlace ℚ)
    (ell : AscendingWeight 4) :
    uniformizerDiagonal v ell.val ∈ GodementJacquet.integralMatrixTest v ↔
      ∀ i : Fin 4, 0 ≤ ell.val i := by
  change (uniformizerDiagonal v ell.val).val ∈ (Place.fin v).subring.matrix ↔ _
  rw [uniformizerDiagonal_matrix]
  constructor
  · intro h i
    have hi' : (Matrix.diagonal (fun j => (v.uniformizer : (Place.fin v).Completion) ^ (ell.val j)) i i) ∈
        Local.integers (Place.fin v).Completion := h i i
    rw [Matrix.diagonal_apply_eq, ← Units.val_zpow_eq_zpow_val, Local.mem_integers,
        ← v.ord_nonneg_iff, v.ord_zpow, v.ord_uniformizer, mul_one] at hi'
    exact hi'
  · intro h i j
    by_cases hij : i = j
    · subst hij
      change (Matrix.diagonal (fun m => (v.uniformizer : (Place.fin v).Completion) ^ (ell.val m)) i i) ∈
        Local.integers (Place.fin v).Completion
      rw [Matrix.diagonal_apply_eq, ← Units.val_zpow_eq_zpow_val, Local.mem_integers,
          ← v.ord_nonneg_iff, v.ord_zpow, v.ord_uniformizer, mul_one]
      exact h i
    · change (Matrix.diagonal (fun m => (v.uniformizer : (Place.fin v).Completion) ^ (ell.val m)) i j) ∈
        (Place.fin v).subring
      rw [Matrix.diagonal_apply_ne _ hij]
      exact (Place.fin v).subring.zero_mem

private lemma mem_detShellCartanWeights4_iff (k : ℕ) (ell : AscendingWeight 4) :
    ell ∈ detShellCartanWeights4 k ↔
      (∀ i : Fin 4, 0 ≤ ell.val i) ∧ (∑ i : Fin 4, ell.val i) = (k : ℤ) := by
  unfold detShellCartanWeights4
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨_, _, hsum⟩, hw_eq⟩
    have hell_eq : ell.val = fun i => (w i : ℤ) := (congrArg Subtype.val hw_eq).symm
    refine ⟨fun i => ?_, ?_⟩
    · rw [hell_eq]; exact Int.natCast_nonneg (w i)
    · rw [hell_eq, ← hsum]; push_cast; rfl
  · rintro ⟨hnonneg, hsum⟩
    let w : Fin 4 → ℕ := fun i => (ell.val i).toNat
    have hw_cast (i : Fin 4) : (w i : ℤ) = ell.val i := Int.toNat_of_nonneg (hnonneg i)
    have hw_sum : (∑ i : Fin 4, w i) = k := by
      apply Int.ofNat.inj
      change ((∑ i : Fin 4, w i : ℕ) : ℤ) = (k : ℤ)
      rw [Nat.cast_sum]
      exact (Finset.sum_congr rfl fun i _ => hw_cast i).trans hsum
    have hw_lt (i : Fin 4) : w i < k + 1 := by
      have hle : w i ≤ ∑ j : Fin 4, w j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hw_mono : Monotone w := fun i j hij => by
      have := ell.2 hij
      have hi := hw_cast i
      have hj := hw_cast j
      omega
    exact ⟨w, ⟨hw_lt, hw_mono, hw_sum⟩, Subtype.ext (funext hw_cast)⟩

private def detShellSet4 (v : FinPlace ℚ) (k : ℕ) : Set (FinitePlaceGL 4 v) :=
  ⋃ ell : (detShellCartanWeights4 k), doubleCosetSet4 v ell.1

private lemma detShellSet4_measurable (v : FinPlace ℚ) (k : ℕ) :
    MeasurableSet (detShellSet4 v k) :=
  MeasurableSet.iUnion fun ell => doubleCosetSet4_measurable v ell.1

private lemma mem_detShellSet4_iff (v : FinPlace ℚ) (k : ℕ) (g : FinitePlaceGL 4 v) :
    g ∈ detShellSet4 v k ↔
      g ∈ GodementJacquet.integralMatrixTest v ∧ v.ord g.det = (k : ℤ) := by
  simp only [detShellSet4, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨ell, hell⟩, hg⟩
    obtain ⟨hnonneg, hsum⟩ := (mem_detShellCartanWeights4_iff k ell).mp hell
    obtain ⟨U, V, rfl⟩ := mem_doubleCosetSet4_decomp v hg
    have hint : U.val * uniformizerDiagonal v ell.val * V.val ∈
        GodementJacquet.integralMatrixTest v := by
      rw [mem_integralMatrixTest_mul_right4, GodementJacquet.mem_integralMatrixTest_mul_left]
      exact (uniformizerDiagonal_mem_integralMatrixTest_iff4 v ell).mpr hnonneg
    have hdet : v.ord (U.val * uniformizerDiagonal v ell.val * V.val).det = (k : ℤ) := by
      rw [map_mul, map_mul, v.ord_mul, v.ord_mul,
          GodementJacquet.determinant_order_eq_zero_of_integral v U.val U.2,
          GodementJacquet.determinant_order_eq_zero_of_integral v V.val V.2,
          uniformizerDiagonal_det_order, zero_add, add_zero, hsum]
    exact ⟨hint, hdet⟩
  · rintro ⟨hint, hdet⟩
    obtain ⟨ell, U, V, hEq⟩ := finitePlace_hasUniformizerCartan 4 v g
    have hg_dc : g ∈ doubleCosetSet4 v ell := by
      change DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) g =
        DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) (uniformizerDiagonal v ell.val)
      rw [hEq]
      exact (DoubleCoset.eq.mpr ⟨U.val, U.2, V.val, V.2, rfl⟩).symm
    have hint_diag : uniformizerDiagonal v ell.val ∈ GodementJacquet.integralMatrixTest v := by
      rw [hEq, mem_integralMatrixTest_mul_right4,
          GodementJacquet.mem_integralMatrixTest_mul_left] at hint
      exact hint
    have hnonneg := (uniformizerDiagonal_mem_integralMatrixTest_iff4 v ell).mp hint_diag
    have hsum : (∑ i : Fin 4, ell.val i) = (k : ℤ) := by
      rw [hEq, map_mul, map_mul, v.ord_mul, v.ord_mul,
          GodementJacquet.determinant_order_eq_zero_of_integral v U.val U.2,
          GodementJacquet.determinant_order_eq_zero_of_integral v V.val V.2,
          uniformizerDiagonal_det_order, zero_add, add_zero] at hdet
      exact hdet
    exact ⟨⟨ell, (mem_detShellCartanWeights4_iff k ell).mpr ⟨hnonneg, hsum⟩⟩, hg_dc⟩

private theorem cartanCoefficients_detShellIndicator4 (v : FinPlace ℚ) (k : ℕ)
    (ell : AscendingWeight 4) :
    cartanCoefficients v (detShellIndicatorHecke4 v k) ell =
      if ell ∈ detShellCartanWeights4 k then 1 else 0 := by
  classical
  rw [detShellIndicatorHecke4, _root_.map_sum]
  simp only [Finsupp.finsetSum_apply, cartanCoefficients_operator, Finsupp.single_apply]
  by_cases he : ell ∈ detShellCartanWeights4 k
  · rw [ite_eq_left he, Finset.sum_eq_single ell]
    · simp
    · intro b hb hbe
      simp [hbe]
    · exact fun h => (h he).elim
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro b hb
    have hbne : b ≠ ell := fun h => he (h ▸ hb)
    simp [hbne]

/-- The actual operator symbol is the normalized pointwise indicator. -/
theorem detShellHeckeOperator4_symbol (v : FinPlace ℚ) (k : ℕ)
    (g : FinitePlaceGL 4 v) :
    (CompactOpenHecke.symbol (Hyperspecial 4 v) (detShellHeckeOperator4 v k)).val.coeff
        (QuotientGroup.mk g) =
      ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) * detShellMatrixIndicator4 v k g := by
  classical
  obtain ⟨ell, U, V, hEq⟩ := finitePlace_hasUniformizerCartan 4 v g
  have hdc : DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) g =
      cartanDoubleCoset v ell := by
    rw [hEq]
    exact (DoubleCoset.eq.mpr ⟨U.val,U.2,V.val,V.2,rfl⟩).symm
  have hs : g ∈ detShellSet4 v k ↔ ell ∈ detShellCartanWeights4 k := by
    simp only [detShellSet4, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨e,he⟩,hg⟩
      change DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) g =
        cartanDoubleCoset v e at hg
      have h : ell = e := cartanDoubleCoset_injective v (hdc.symm.trans hg)
      exact h.symm ▸ he
    · intro he
      exact ⟨⟨ell,he⟩,hdc⟩
  have hi : detShellMatrixIndicator4 v k g =
      if ell ∈ detShellCartanWeights4 k then 1 else 0 := by
    have he := (mem_detShellSet4_iff v k g).symm.trans hs
    by_cases hm : ell ∈ detShellCartanWeights4 k
    · rw [detShellMatrixIndicator4, ite_eq_left (he.mpr hm), ite_eq_left hm]
    · rw [detShellMatrixIndicator4, ite_eq_right (fun h => hm (he.mp h)), ite_eq_right hm]
  have hc : DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v) g =
      DoubleCoset.mk (Hyperspecial 4 v) (Hyperspecial 4 v)
        (uniformizerDiagonal v ell.val) := hdc
  have hsym := CompactOpenHecke.invariant_coeff_of_doubleClass_eq (Hyperspecial 4 v)
    (CompactOpenHecke.symbol (Hyperspecial 4 v) (detShellHeckeOperator4 v k)) hc
  rw [hsym, ← cartanCoefficients_apply, detShellHeckeOperator4, map_smul,
    Finsupp.smul_apply, smul_eq_mul, cartanCoefficients_detShellIndicator4, hi]

private theorem detShellHeckeOperator4_zero (v : FinPlace ℚ) :
    detShellHeckeOperator4 v 0 = 1 := by
  have he : detShellCartanWeights4 0 = {constantCartanWeight 4 0} := by
    ext ell
    simp only [Finset.mem_singleton, mem_detShellCartanWeights4_iff, Nat.cast_zero]
    constructor
    · rintro ⟨hn,hs⟩
      apply Subtype.ext
      funext i
      change ell.val i = 0
      have hlo : 0 ≤ ell.val i := hn i
      have hle : ell.val i ≤ ∑ j : Fin 4, ell.val j :=
        Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      omega
    · rintro rfl
      simp [constantCartanWeight]
  simp [detShellHeckeOperator4, detShellIndicatorHecke4, he, cartanOperator_constant_zero]

/-- The Hecke vector in the spectral trace is precisely the pointwise
test function in the geometric orbital integral, at every finite place. -/
theorem beLocalHecke4_symbol (p : ℕ) (hp : p.Prime) (k : ℕ)
    (v : FinPlace ℚ) (g : FinitePlaceGL 4 v) :
    (CompactOpenHecke.symbol (Hyperspecial 4 v) (beLocalHecke4 p hp k v)).val.coeff
      (QuotientGroup.mk g) = beLocalTestFunction4 p hp k v g := by
  classical
  by_cases hv : v = ratPlaceOfPrime p hp
  · simp only [beLocalHecke4, beLocalTestFunction4, ite_eq_left hv]
    exact detShellHeckeOperator4_symbol v k g
  · rw [beLocalHecke4, ite_eq_right hv, beLocalTestFunction4, ite_eq_right hv,
      ← detShellHeckeOperator4_zero v]
    simpa using detShellHeckeOperator4_symbol v 0 g

private lemma integralMatrixTest_eq_iUnion_detShellSet4 (v : FinPlace ℚ) :
    (GodementJacquet.integralMatrixTest v : Set (FinitePlaceGL 4 v)) =
      ⋃ k : ℕ, detShellSet4 v k := by
  ext g
  simp only [Set.mem_iUnion, mem_detShellSet4_iff]
  constructor
  · intro hg
    obtain ⟨ell, U, V, hEq⟩ := finitePlace_hasUniformizerCartan 4 v g
    have hint_diag : uniformizerDiagonal v ell.val ∈ GodementJacquet.integralMatrixTest v := by
      rw [hEq, mem_integralMatrixTest_mul_right4,
          GodementJacquet.mem_integralMatrixTest_mul_left] at hg
      exact hg
    have hnonneg := (uniformizerDiagonal_mem_integralMatrixTest_iff4 v ell).mp hint_diag
    have hord : v.ord g.det = ∑ i : Fin 4, ell.val i := by
      rw [hEq, map_mul, map_mul, v.ord_mul, v.ord_mul,
          GodementJacquet.determinant_order_eq_zero_of_integral v U.val U.2,
          GodementJacquet.determinant_order_eq_zero_of_integral v V.val V.2,
          uniformizerDiagonal_det_order, zero_add, add_zero]
    have hord_nn : 0 ≤ v.ord g.det := by
      rw [hord]; exact Finset.sum_nonneg fun i _ => hnonneg i
    exact ⟨(v.ord g.det).toNat, hg, (Int.toNat_of_nonneg hord_nn).symm⟩
  · rintro ⟨_, hg, _⟩; exact hg

private lemma sphericalVector_eqOn_leftCosetSet4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) :
    EqOn (fun _ : FinitePlaceGL 4 v =>
        (normalizedSphericalVector v α).valueAt v α (Quotient.out c))
      ((normalizedSphericalVector v α).valueAt v α) (leftCosetSet4 v c) := by
  intro g hg
  obtain ⟨k, rfl⟩ := mem_leftCosetSet4_decomp v hg
  have h1 := sphericalValue_mul_left_right v α (normalizedSphericalVector v α)
    1 (Quotient.out c) k
  simpa using h1.symm

private lemma integrableOn_leftCosetSet4_sphericalVector (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (c : FinitePlaceGL 4 v ⧸ Hyperspecial 4 v) :
    IntegrableOn ((normalizedSphericalVector v α).valueAt v α) (leftCosetSet4 v c)
      (RankinSelberg.finitePlaceSphericalHaar 4 v) := by
  refine (integrableOn_const ?_).congr_fun
    (sphericalVector_eqOn_leftCosetSet4 v α c) (leftCosetSet4_measurable v c)
  rw [leftCosetSet4_unitMass]; exact ENNReal.one_ne_top

private lemma integrableOn_doubleCosetSet4_sphericalVector (v : FinPlace ℚ) (α : Fin 4 → ℂˣ)
    (ell : AscendingWeight 4) :
    IntegrableOn ((normalizedSphericalVector v α).valueAt v α) (doubleCosetSet4 v ell)
      (RankinSelberg.finitePlaceSphericalHaar 4 v) := by
  rw [doubleCosetSet4_eq_biUnion]
  have hEq : (⋃ c : (sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset,
      leftCosetSet4 v c.1) =
      ⋃ c ∈ (sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset,
        leftCosetSet4 v c := by
    ext g; simp
  rw [hEq]
  exact integrableOn_finset_iUnion.mpr fun c _ =>
    integrableOn_leftCosetSet4_sphericalVector v α c

private lemma integral_doubleCosetSet4_sphericalVector (v : FinPlace ℚ)
    (α : Fin 4 → ℂˣ) (ell : AscendingWeight 4) :
    (∫ g in doubleCosetSet4 v ell,
      (normalizedSphericalVector v α).valueAt v α g
      ∂RankinSelberg.finitePlaceSphericalHaar 4 v) =
    evaluateSymmetricLaurent α
      (finitePlaceNormalizedSatake 3 v (cartanOperator v ell)) := by
  let μ := RankinSelberg.finitePlaceSphericalHaar 4 v
  let f := normalizedSphericalVector v α
  let S := (sphericalCosetSupport_finite v (uniformizerDiagonal v ell.val)).toFinset
  have hdisj : Pairwise (Function.onFun Disjoint (fun c : S => leftCosetSet4 v c.1)) := by
    intro c₁ c₂ hne
    change Disjoint (leftCosetSet4 v c₁.1) (leftCosetSet4 v c₂.1)
    rw [Set.disjoint_left]
    intro g hg1 hg2
    apply hne
    apply Subtype.ext
    exact hg1.symm.trans hg2
  have hmeas (c : S) : MeasurableSet (leftCosetSet4 v c.1) := leftCosetSet4_measurable v c.1
  have hfin_int : IntegrableOn (f.valueAt v α) (⋃ c : S, leftCosetSet4 v c.1) μ := by
    rw [← doubleCosetSet4_eq_biUnion]
    exact integrableOn_doubleCosetSet4_sphericalVector v α ell
  rw [doubleCosetSet4_eq_biUnion,
      integral_iUnion hmeas hdisj hfin_int,
      tsum_fintype]
  have hterm (c : S) :
      (∫ g in leftCosetSet4 v c.1, f.valueAt v α g ∂μ) =
        f.valueAt v α (Quotient.out c.1) := by
    rw [setIntegral_congr_fun (leftCosetSet4_measurable v c.1)
          (fun g hg => (sphericalVector_eqOn_leftCosetSet4 v α c.1 hg).symm),
        setIntegral_const, Measure.real, leftCosetSet4_unitMass, ENNReal.toReal_one, one_smul]
  simp_rw [hterm]
  have hsum_coe : (∑ c : S, f.valueAt v α (Quotient.out c.1)) =
      ∑ c ∈ S, f.valueAt v α (1 * Quotient.out c) := by
    rw [← Finset.sum_attach S (fun c => f.valueAt v α (1 * Quotient.out c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [one_mul]
  rw [hsum_coe]
  exact cartanOperator_doubleCosetValue_eq_satake_eval v α ell

private lemma determinantWeight_on_detShell4 (v : FinPlace ℚ) (k : ℕ) (σ : ℝ)
    {g : FinitePlaceGL 4 v} (hg : v.ord g.det = (k : ℤ)) :
    GodementJacquet.determinantWeight (n := 4) v (σ : ℂ) g =
      ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) *
        (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) ^ k := by
  let q_nat : ℕ := v.asIdeal.absNorm
  have hq_gt1 : 1 < q_nat := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : (0 : ℝ) < (q_nat : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans hq_gt1)
  unfold GodementJacquet.determinantWeight
  rw [hg]
  have hbase : (v.asIdeal.absNorm : ℂ) = ((q_nat : ℝ) : ℂ) := by norm_cast
  have hcpow : ((q_nat : ℝ) : ℂ) ^ (-(k : ℤ) * ((σ : ℂ) + ((4 : ℕ) - 1 : ℂ) / 2)) =
      ((q_nat : ℝ) : ℂ) ^ ((-(3 * (k : ℝ)) / 2 + -(k : ℝ) * σ : ℝ) : ℂ) := by
    congr 1; push_cast; ring
  rw [hbase, hcpow, ← Complex.ofReal_cpow hq_pos.le,
      Real.rpow_add hq_pos]
  have hpart1 : (((q_nat : ℝ) ^ (-(3 * (k : ℝ)) / 2) : ℝ) : ℂ) =
      ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) := by
    have hr : (q_nat : ℝ) ^ (-(3 * (k : ℝ)) / 2) = (Real.sqrt (q_nat : ℝ))⁻¹ ^ (3 * k) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    rw [hr]
    simp [residueCardSqrt, q_nat]
  have hpart2 : (((q_nat : ℝ) ^ (-(k : ℝ) * σ) : ℝ) : ℂ) =
      (((q_nat : ℝ) ^ (-σ) : ℝ) : ℂ) ^ k := by
    have hr2 : (q_nat : ℝ) ^ (-(k : ℝ) * σ) = ((q_nat : ℝ) ^ (-σ)) ^ k := by
      rw [← Real.rpow_natCast ((q_nat : ℝ) ^ (-σ)) k, ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    rw [hr2, Complex.ofReal_pow]
  rw [Complex.ofReal_mul, hpart1, hpart2]

private lemma integral_finset_doubleCosetSet4_sphericalVector (v : FinPlace ℚ)
    (α : Fin 4 → ℂˣ) (S : Finset (AscendingWeight 4)) :
    (∫ g in ⋃ ell ∈ S, doubleCosetSet4 v ell,
      (normalizedSphericalVector v α).valueAt v α g
      ∂RankinSelberg.finitePlaceSphericalHaar 4 v) =
    ∑ ell ∈ S,
      evaluateSymmetricLaurent α
        (finitePlaceNormalizedSatake 3 v (cartanOperator v ell)) := by
  have hdisj : Set.PairwiseDisjoint (S : Set (AscendingWeight 4)) (doubleCosetSet4 v) := by
    intro e₁ _ e₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro g hg1 hg2
    exact hne (cartanDoubleCoset_injective v (hg1.symm.trans hg2))
  rw [MeasureTheory.integral_biUnion_finset S
        (fun ell _ => doubleCosetSet4_measurable v ell) hdisj
        (fun ell _ => integrableOn_doubleCosetSet4_sphericalVector v α ell)]
  exact Finset.sum_congr rfl fun ell _ => integral_doubleCosetSet4_sphericalVector v α ell

private lemma detShellSet4_eq_biUnion (v : FinPlace ℚ) (k : ℕ) :
    detShellSet4 v k = ⋃ ell ∈ detShellCartanWeights4 k, doubleCosetSet4 v ell := by
  ext g
  simp [detShellSet4]

private lemma integral_detShellSet4_sphericalVector (v : FinPlace ℚ)
    (α : Fin 4 → ℂˣ) (k : ℕ) :
    ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) *
      (∫ g in detShellSet4 v k, (normalizedSphericalVector v α).valueAt v α g
        ∂RankinSelberg.finitePlaceSphericalHaar 4 v) =
    evaluateSymmetricLaurent α
      (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k)) := by
  rw [detShellSet4_eq_biUnion,
      integral_finset_doubleCosetSet4_sphericalVector,
      ← eval_satake_detShell4]

private lemma integral_detShellSet4_vectorZeta4 (v : FinPlace ℚ)
    (α : Fin 4 → ℂˣ) (σ : ℝ) (k : ℕ) :
    (∫ g in detShellSet4 v k,
      GodementJacquet.vectorZetaIntegrand v α (σ : ℂ) g
      ∂RankinSelberg.finitePlaceSphericalHaar 4 v) =
    evaluateSymmetricLaurent α
      (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k)) *
      (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) ^ k := by
  let μ := RankinSelberg.finitePlaceSphericalHaar 4 v
  have hshell_congr :
      (∫ g in detShellSet4 v k,
        GodementJacquet.vectorZetaIntegrand v α (σ : ℂ) g ∂μ) =
      ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ) *
        (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) ^ k) *
        ∫ g in detShellSet4 v k, (normalizedSphericalVector v α).valueAt v α g ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (detShellSet4_measurable v k) fun g hg => ?_
    obtain ⟨hg_mat, hg_ord⟩ := (mem_detShellSet4_iff v k g).mp hg
    unfold GodementJacquet.vectorZetaIntegrand
    rw [Set.indicator_of_mem hg_mat, determinantWeight_on_detShell4 v k σ hg_ord]
    ring
  rw [hshell_congr, ← integral_detShellSet4_sphericalVector v α k]
  ring

private lemma hasSum_eval_detShellSatake4 (v : FinPlace ℚ) (α : Fin 4 → ℂˣ) (σ : ℝ)
    (hσ : ∀ i : Fin 4, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖ < 1) :
    HasSum
      (fun k : ℕ =>
        evaluateSymmetricLaurent α
          (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k)) *
          (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) ^ k)
      (∏ i : Fin 4,
        (1 - (α i : ℂ) * (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ))⁻¹) := by
  let μ := RankinSelberg.finitePlaceSphericalHaar 4 v
  have hμ_unit : μ (Hyperspecial 4 v : Set (FinitePlaceGL 4 v)) = 1 :=
    RankinSelberg.finitePlaceSphericalHaar_unitMass v
  obtain ⟨hV_int, hV_eq⟩ := GodementJacquet.vectorZeta_of_matrixKernel v α (σ : ℂ) μ hμ_unit
    (GodementJacquet.matrixVectorKernel_integrable v α (σ : ℂ) hσ)
  have hc : GodementJacquet.integralGroupMatrixMass v 4 ≠ ∞ := by
    rw [GodementJacquet.integralGroupMatrixMass_eq_cubeProbability v]
    exact measure_ne_top _ _
  have hc' : ((GodementJacquet.integralGroupMatrixMass v 4).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos
      (GodementJacquet.integralGroupMatrixMass_ne_zero v 4) hc).ne'
  have hdisj_k : Pairwise (Function.onFun Disjoint (detShellSet4 v)) := by
    intro k₁ k₂ hne
    change Disjoint (detShellSet4 v k₁) (detShellSet4 v k₂)
    rw [Set.disjoint_left]
    intro g hg1 hg2
    rw [mem_detShellSet4_iff] at hg1 hg2
    exact hne (Int.ofNat.inj (hg1.2.symm.trans hg2.2))
  have hIntOn : IntegrableOn (GodementJacquet.vectorZetaIntegrand v α (σ : ℂ))
      (⋃ k : ℕ, detShellSet4 v k) μ := hV_int.integrableOn
  have hSum_k := MeasureTheory.hasSum_integral_iUnion (detShellSet4_measurable v) hdisj_k hIntOn
  have hTotal :
      (∫ g in ⋃ k : ℕ, detShellSet4 v k,
        GodementJacquet.vectorZetaIntegrand v α (σ : ℂ) g ∂μ) =
      ∏ i : Fin 4,
        (1 - (α i : ℂ) * (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ))⁻¹ := by
    rw [← integralMatrixTest_eq_iUnion_detShellSet4]
    have hind : (∫ g in GodementJacquet.integralMatrixTest v,
        GodementJacquet.vectorZetaIntegrand v α (σ : ℂ) g ∂μ) =
        ∫ g, GodementJacquet.vectorZetaIntegrand v α (σ : ℂ) g ∂μ := by
      unfold GodementJacquet.vectorZetaIntegrand
      rw [← integral_indicator (GodementJacquet.integralMatrixTest_measurable v),
          Set.indicator_indicator, Set.inter_self]
    rw [hind, hV_eq, GodementJacquet.integral_matrixVectorKernel_eq v α (σ : ℂ) hσ,
        Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hq_nat : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (Nat.zero_lt_one.trans hq_nat)
    have hpow : (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ)) =
        (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [show (v.asIdeal.absNorm : ℂ) = ((v.asIdeal.absNorm : ℝ) : ℂ) by norm_cast,
          show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hq_pos.le]
    rw [hpow]
  rw [hTotal] at hSum_k
  exact hSum_k.congr_fun fun k => (integral_detShellSet4_vectorZeta4 v α σ k).symm

/-- **Clause (2a)**: The normalized Satake image of the determinant-shell spherical Hecke operator
`detShellHeckeOperator4 v k` is `hsymmLaurent4 k`. -/
theorem finitePlaceNormalizedSatake_detShellHeckeOperator4 (v : FinPlace ℚ) (k : ℕ) :
    finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k) = hsymmLaurent4 k := by
  have heval_eq : ∀ (α : Fin 4 → ℂˣ) (n : ℕ),
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v n)) =
        evaluateSymmetricLaurent α (hsymmLaurent4 n) := by
    intro α
    let q_real : ℝ := (v.asIdeal.absNorm : ℝ)
    have hq_nat : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hq_gt1 : 1 < q_real := show (1 : ℝ) < (v.asIdeal.absNorm : ℝ) by exact_mod_cast hq_nat
    have hq_pos : 0 < q_real := zero_lt_one.trans hq_gt1
    -- Choose `M₀ : ℝ` large enough that `∀ i, ‖(α i : ℂ)‖ * q_real ^ (-M₀) < 1`
    let B : ℝ := 1 + ∑ i : Fin 4, ‖(α i : ℂ)‖
    have hB_pos : 1 ≤ B := by
      dsimp [B]
      have hnn : 0 ≤ ∑ i : Fin 4, ‖(α i : ℂ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    let σ₀ : ℝ := Real.log B / Real.log q_real + 1
    let z_seq : ℕ → ℝ := fun m => q_real ^ (-(σ₀ + (m : ℝ)))
    have hz_pos (m : ℕ) : 0 < z_seq m := Real.rpow_pos_of_pos hq_pos _
    have hz_tendsto : Tendsto z_seq atTop (𝓝 0) := by
      have hexp : z_seq = fun m : ℕ => (q_real ^ (-σ₀)) * ((q_real⁻¹) ^ m) := by
        funext m
        dsimp [z_seq]
        rw [neg_add, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le,
            Real.rpow_neg hq_pos.le, Real.rpow_natCast, inv_pow]
      rw [hexp]
      have hinv_lt1 : q_real⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) hinv_lt1).const_mul
        (q_real ^ (-σ₀))
    apply powerSeries_coeff_eq_of_seq _ _ z_seq hz_pos hz_tendsto
    intro m
    let σ : ℝ := σ₀ + (m : ℝ)
    have hσ_bound (i : Fin 4) :
        ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
      have hpow : (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ)) = ((z_seq m : ℝ) : ℂ) := by
        dsimp [z_seq, σ, q_real]
        rw [show (v.asIdeal.absNorm : ℂ) = ((v.asIdeal.absNorm : ℝ) : ℂ) by norm_cast,
            show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow hq_pos.le]
      rw [hpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hz_pos m).le]
      have hai_le : ‖(α i : ℂ)‖ < B := by
        dsimp [B]
        have hle := Finset.single_le_sum (fun j _ => norm_nonneg (α j : ℂ)) (Finset.mem_univ i)
        linarith
      have hlogq_pos : 0 < Real.log q_real := Real.log_pos hq_gt1
      have hσ_gt : Real.log B / Real.log q_real < σ := by
        dsimp [σ, σ₀]; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      have hB_lt_qσ : B < q_real ^ σ := by
        rw [div_lt_iff₀ hlogq_pos] at hσ_gt
        have hexp_lt := Real.exp_lt_exp.mpr hσ_gt
        rwa [Real.exp_log (zero_lt_one.trans_le hB_pos), mul_comm,
             ← Real.rpow_def_of_pos hq_pos] at hexp_lt
      have hzm_lt : z_seq m < B⁻¹ := by
        dsimp [z_seq]
        change q_real ^ (-σ) < B⁻¹
        rw [Real.rpow_neg hq_pos.le]
        exact inv_strictAnti₀ (zero_lt_one.trans_le hB_pos) hB_lt_qσ
      calc ‖(α i : ℂ)‖ * z_seq m
          ≤ B * z_seq m := mul_le_mul_of_nonneg_right hai_le.le (hz_pos m).le
        _ < B * B⁻¹ := mul_lt_mul_of_pos_left hzm_lt (zero_lt_one.trans_le hB_pos)
        _ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le hB_pos).ne'
    have hσ_bound' (i : Fin 4) : ‖(α i : ℂ) * ((z_seq m : ℝ) : ℂ)‖ < 1 := by
      have hpow : (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ)) = ((z_seq m : ℝ) : ℂ) := by
        dsimp [z_seq, σ, q_real]
        rw [show (v.asIdeal.absNorm : ℂ) = ((v.asIdeal.absNorm : ℝ) : ℂ) by norm_cast,
            show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow hq_pos.le]
      have hi := hσ_bound i
      rwa [hpow] at hi
    exact ⟨_, hasSum_eval_detShellSatake4 v α σ hσ_bound,
           hasSum_eval_hsymmLaurent4 α ((z_seq m : ℝ) : ℂ) hσ_bound'⟩
  exact symmetricLaurent4_ext_eval _ _ fun α => heval_eq α k

/-! ## 5. Explicit Representation Traces (`Nat.choose (k + 3) 3` and Gaussian `q`-Binomial) -/

/-- **Clause (2c)**: At every finite place `v` and degree `k`,
`localPrincipalSeriesTrace4 v (detShellHeckeOperator4 v k) = Nat.choose (k + 3) 3`. -/
theorem localPrincipalSeriesTrace4_detShell (v : FinPlace ℚ) (k : ℕ) :
    localPrincipalSeriesTrace4 v (detShellHeckeOperator4 v k) =
      (Nat.choose (k + 3) 3 : ℂ) := by
  unfold localPrincipalSeriesTrace4
  rw [principalSeriesTrace_eq_satake_eval,
      finitePlaceNormalizedSatake_detShellHeckeOperator4]
  change evaluateLaurent (fun _ : Fin 4 => (1 : ℂˣ))
    (polynomialToLaurent 4 (MvPolynomial.hsymm (Fin 4) ℂ k)) = _
  rw [evaluateLaurent_polynomial, MvPolynomial.hsymm, _root_.map_sum]
  have h1 : ∀ s : Sym (Fin 4) k,
      (MvPolynomial.aeval fun _ : Fin 4 => ((1 : ℂˣ) : ℂ))
        ((s.1.map (MvPolynomial.X (R := ℂ))).prod) = (1 : ℂ) := by
    intro s
    have hind : ∀ m : Multiset (Fin 4),
        (MvPolynomial.aeval fun _ : Fin 4 => ((1 : ℂˣ) : ℂ))
          ((m.map (MvPolynomial.X (R := ℂ))).prod) = (1 : ℂ) := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, mul_one]
        simp
    exact hind s.1
  simp_rw [h1, Finset.sum_const, Finset.card_univ,
           Sym.card_sym_eq_choose, Fintype.card_fin]
  have hchoose : Nat.choose (4 + k - 1) k = Nat.choose (k + 3) 3 := by
    rw [show 4 + k - 1 = k + 3 by omega]
    exact Nat.choose_symm_add
  rw [hchoose, nsmul_eq_mul, mul_one]

private lemma hasSum_telescoping_step
    (A B : ℕ → ℂ) (x w S_A : ℂ)
    (hw : ‖w‖ < 1) (hB_bdd : ∃ M : ℝ, ∀ k : ℕ, ‖B k‖ ≤ M)
    (hB0 : B 0 = 1) (hA0 : A 0 = 1)
    (hdiff : ∀ k : ℕ, B (k + 1) - B k = x ^ (k + 1) * A (k + 1))
    (hSumA : HasSum (fun k : ℕ => A k * (x * w) ^ k) S_A) :
    HasSum (fun k : ℕ => B k * w ^ k) ((1 - w)⁻¹ * S_A) := by
  have hSumB_summable : Summable (fun k : ℕ => B k * w ^ k) := by
    obtain ⟨M, hM⟩ := hB_bdd
    have hgeom : Summable (fun k : ℕ => (max M 0) * ‖w‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (max M 0)
    refine Summable.of_norm_bounded hgeom fun k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((hM k).trans (le_max_left M 0)) (pow_nonneg (norm_nonneg w) k)
  let S_B : ℂ := ∑' k : ℕ, B k * w ^ k
  have hSB : HasSum (fun k : ℕ => B k * w ^ k) S_B := hSumB_summable.hasSum
  have hSB_shift : HasSum (fun k : ℕ => B (k + 1) * w ^ (k + 1)) (S_B - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hSB
    simpa [Finset.sum_range_one, hB0] using h1
  have hSB_mul : HasSum (fun k : ℕ => B k * w ^ (k + 1)) (w * S_B) :=
    (hSB.mul_left w).congr_fun fun k => by rw [pow_succ]; ring
  have hSA_shift : HasSum (fun k : ℕ => A (k + 1) * (x * w) ^ (k + 1)) (S_A - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hSumA
    simpa [Finset.sum_range_one, hA0] using h1
  have hsub := hSB_shift.sub hSB_mul
  have heq_fun : (fun k : ℕ => B (k + 1) * w ^ (k + 1) - B k * w ^ (k + 1)) =
      (fun k : ℕ => A (k + 1) * (x * w) ^ (k + 1)) := by
    funext k
    calc B (k + 1) * w ^ (k + 1) - B k * w ^ (k + 1)
        = (B (k + 1) - B k) * w ^ (k + 1) := by ring
      _ = (x ^ (k + 1) * A (k + 1)) * w ^ (k + 1) := by rw [hdiff k]
      _ = A (k + 1) * (x * w) ^ (k + 1) := by rw [mul_pow]; ring
  rw [heq_fun] at hsub
  have hEq : (S_B - 1) - w * S_B = S_A - 1 := hsub.unique hSA_shift
  have h1mw_ne : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := sub_eq_zero.mp h0 |>.symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  have hSB_val : S_B = (1 - w)⁻¹ * S_A := by
    have hlin : (1 - w) * S_B = S_A := by linear_combination hEq
    rw [← hlin, inv_mul_cancel_left₀ h1mw_ne]
  rwa [← hSB_val]

/-- **Clause (2b)**: At every finite place `v` and degree `k`,
`localTrivialTrace4 v (detShellHeckeOperator4 v k) = (√q)^{3k} ∏_{j=1}^3 (1 - q^{-(k+j)}) / (1 - q^{-j})`. -/
theorem localTrivialTrace4_detShell (v : FinPlace ℚ) (k : ℕ) :
    let q : ℂ := (v.asIdeal.absNorm : ℂ)
    localTrivialTrace4 v (detShellHeckeOperator4 v k) =
      ((residueCardSqrt v : ℂ) ^ (3 * k)) *
        ∏ j ∈ Finset.Icc 1 3,
          (1 - q ^ (-((k + j : ℕ) : ℤ))) / (1 - q ^ (-(j : ℤ))) := by
  dsimp only []
  rw [localTrivialTrace4_detShell_eq_satake_eval,
      finitePlaceNormalizedSatake_detShellHeckeOperator4]
  let q_real : ℝ := (v.asIdeal.absNorm : ℝ)
  have hq_nat : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_gt1 : 1 < q_real := show (1 : ℝ) < (v.asIdeal.absNorm : ℝ) by exact_mod_cast hq_nat
  let q : ℂ := (v.asIdeal.absNorm : ℂ)
  let x : ℂ := q⁻¹
  have hx_norm : ‖x‖ < 1 := by
    dsimp [x, q]
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq_gt1
  have h1mx : 1 - x ≠ 0 := fun h => hx_norm.ne (by rw [sub_eq_zero.mp h |>.symm, norm_one])
  have h1mx2 : 1 - x ^ 2 ≠ 0 := fun h => by
    have : ‖x ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg x]
    exact this.ne (by rw [sub_eq_zero.mp h |>.symm, norm_one])
  have h1mx3 : 1 - x ^ 3 ≠ 0 := fun h => by
    have : ‖x ^ 3‖ < 1 := by
      rw [norm_pow]; calc ‖x‖ ^ 3 ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg x) hx_norm.le (by omega)
        _ < 1 := by simpa using hx_norm
    exact this.ne (by rw [sub_eq_zero.mp h |>.symm, norm_one])
  let B₀ : ℕ → ℂ := fun _ => 1
  let B₁ : ℕ → ℂ := fun n => (1 - x ^ (n + 1)) / (1 - x)
  let B₂ : ℕ → ℂ := fun n => B₁ n * ((1 - x ^ (n + 2)) / (1 - x ^ 2))
  let B₃ : ℕ → ℂ := fun n => B₂ n * ((1 - x ^ (n + 3)) / (1 - x ^ 3))
  have hxn_le1 (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_norm.le
  have hB₁_bdd : ∃ M₁ : ℝ, ∀ n : ℕ, ‖B₁ n‖ ≤ M₁ :=
    ⟨2 / ‖1 - x‖, fun n => by
      dsimp [B₁]; rw [norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖1 - x ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith [hxn_le1 (n + 1)]⟩
  have hB₂_bdd : ∃ M₂ : ℝ, ∀ n : ℕ, ‖B₂ n‖ ≤ M₂ := by
    rcases hB₁_bdd with ⟨M₁, hM₁⟩
    refine ⟨max M₁ 0 * (2 / ‖1 - x ^ 2‖), fun n => ?_⟩
    have hmul : ‖B₂ n‖ = ‖B₁ n‖ * (‖1 - x ^ (n + 2)‖ / ‖1 - x ^ 2‖) := by
      rw [← norm_div, ← norm_mul]
    rw [hmul]
    refine mul_le_mul ((hM₁ n).trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖1 - x ^ (n + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (n + 2)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hxn_le1 (n + 2)]
  have hB₃_bdd : ∃ M₃ : ℝ, ∀ n : ℕ, ‖B₃ n‖ ≤ M₃ := by
    rcases hB₂_bdd with ⟨M₂, hM₂⟩
    refine ⟨max M₂ 0 * (2 / ‖1 - x ^ 3‖), fun n => ?_⟩
    have hmul : ‖B₃ n‖ = ‖B₂ n‖ * (‖1 - x ^ (n + 3)‖ / ‖1 - x ^ 3‖) := by
      rw [← norm_div, ← norm_mul]
    rw [hmul]
    refine mul_le_mul ((hM₂ n).trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖1 - x ^ (n + 3)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (n + 3)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hxn_le1 (n + 3)]
  have hSumB₃ : ∀ (w : ℂ), ‖w‖ < 1 →
      HasSum (fun n : ℕ => B₃ n * w ^ n)
        ((1 - w)⁻¹ * ((1 - x * w)⁻¹ * ((1 - x ^ 2 * w)⁻¹ * (1 - x ^ 3 * w)⁻¹))) := by
    intro w hw
    have hwx : ‖x * w‖ < 1 := by
      rw [norm_mul]; calc ‖x‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hx_norm.le (norm_nonneg w)
        _ < 1 := by simpa using hw
    have hwx2 : ‖x ^ 2 * w‖ < 1 := by
      rw [norm_mul]; calc ‖x ^ 2‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hxn_le1 2) (norm_nonneg w)
        _ < 1 := by simpa using hw
    have hwx3 : ‖x ^ 3 * w‖ < 1 := by
      rw [norm_mul]; calc ‖x ^ 3‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hxn_le1 3) (norm_nonneg w)
        _ < 1 := by simpa using hw
    have h0 : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => B₀ n * u ^ n) (1 - u)⁻¹ := by
      intro u hu; simpa [B₀] using hasSum_geometric_of_norm_lt_one hu
    have h1 : ∀ u : ℂ, ‖u‖ < 1 →
        HasSum (fun n : ℕ => B₁ n * u ^ n) ((1 - u)⁻¹ * (1 - x * u)⁻¹) := by
      intro u hu
      have hux : ‖x * u‖ < 1 := by
        rw [norm_mul]; calc ‖x‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx_norm.le (norm_nonneg u)
          _ < 1 := by simpa using hu
      refine hasSum_telescoping_step B₀ B₁ x u _ hu hB₁_bdd
        (by dsimp [B₁]; simp [div_self h1mx]) rfl
        (fun n => by dsimp [B₀, B₁]; field_simp [h1mx]; ring)
        (h0 (x * u) hux)
    have h2 : ∀ u : ℂ, ‖u‖ < 1 →
        HasSum (fun n : ℕ => B₂ n * u ^ n)
          ((1 - u)⁻¹ * ((1 - x * u)⁻¹ * (1 - x ^ 2 * u)⁻¹)) := by
      intro u hu
      have hux : ‖x * u‖ < 1 := by
        rw [norm_mul]; calc ‖x‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx_norm.le (norm_nonneg u)
          _ < 1 := by simpa using hu
      have h1_xu := h1 (x * u) hux
      rw [show x * (x * u) = x ^ 2 * u by ring] at h1_xu
      refine hasSum_telescoping_step B₁ B₂ x u _ hu hB₂_bdd
        (by dsimp [B₂, B₁]; simp [div_self h1mx, div_self h1mx2])
        (by dsimp [B₁]; simp [div_self h1mx])
        (fun n => by dsimp [B₁, B₂]; field_simp [h1mx, h1mx2]; ring)
        h1_xu
    have h2_xw := h2 (x * w) hwx
    rw [show x * (x * w) = x ^ 2 * w by ring,
        show x ^ 2 * (x * w) = x ^ 3 * w by ring] at h2_xw
    exact hasSum_telescoping_step B₂ B₃ x w _ hw hB₃_bdd
      (by dsimp [B₃, B₂, B₁]; simp [div_self h1mx, div_self h1mx2, div_self h1mx3])
      (by dsimp [B₂, B₁]; simp [div_self h1mx, div_self h1mx2])
      (fun n => by dsimp [B₂, B₃]; field_simp [h1mx2, h1mx3]; ring)
      h2_xw
  -- Compare `c_n := ((residueCardSqrt v : ℂ)⁻¹ ^ (3 * n)) * evaluateSymmetricLaurent (trivialInducing4 v) (hsymmLaurent4 n)`
  -- against `B₃ n` along `w_m = (1 / 2 : ℝ) ^ (m + 1) → 0`!
  let s_unit : ℂˣ := residueCardSqrt v
  have hs_sq : ((s_unit⁻¹ : ℂˣ) : ℂ) ^ 2 = x := by
    dsimp [x, q, s_unit]
    rw [Units.val_inv_eq_inv_val, inv_pow, residueCardSqrt_sq]
  let c_seq : ℕ → ℂ := fun n =>
    (((s_unit⁻¹ : ℂˣ) : ℂ) ^ (3 * n)) *
      evaluateSymmetricLaurent (trivialInducing4 v) (hsymmLaurent4 n)
  let w_seq : ℕ → ℝ := fun m => ((1 : ℝ) / 2) ^ (m + 1)
  have hw_pos (m : ℕ) : 0 < w_seq m := by dsimp [w_seq]; positivity
  have hw_tendsto : Tendsto w_seq atTop (𝓝 0) := by
    have heq : w_seq = fun m : ℕ => ((1 : ℝ) / 2) * (((1 : ℝ) / 2) ^ m) := by
      funext m; dsimp [w_seq]; rw [pow_succ']
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul
      ((1 : ℝ) / 2)
  have hc_eq_B₃ : ∀ n : ℕ, c_seq n = B₃ n := by
    apply powerSeries_coeff_eq_of_seq c_seq B₃ w_seq hw_pos hw_tendsto
    intro m
    let w : ℂ := (w_seq m : ℂ)
    have hw_lt1 : ‖w‖ < 1 := by
      dsimp [w, w_seq]
      rw [Complex.norm_real, Real.norm_of_nonneg (hw_pos m).le]
      calc ((1 : ℝ) / 2) ^ (m + 1) ≤ ((1 : ℝ) / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < 1 := by norm_num
    let z : ℂ := (((s_unit⁻¹ : ℂˣ) : ℂ) ^ 3) * w
    have hαz (i : Fin 4) :
        (trivialInducing4 v i : ℂ) * z = x ^ (i.val) * w := by
      have hs_ne : (s_unit : ℂ) ≠ 0 := Units.ne_zero s_unit
      fin_cases i
      · change ((s_unit ^ (3 : ℤ) : ℂˣ) : ℂ) * ((((s_unit⁻¹ : ℂˣ) : ℂ) ^ 3) * w) = x ^ 0 * w
        simp [Units.val_inv_eq_inv_val, hs_ne]
      · change ((s_unit ^ (1 : ℤ) : ℂˣ) : ℂ) * ((((s_unit⁻¹ : ℂˣ) : ℂ) ^ 3) * w) = x ^ 1 * w
        rw [ ← hs_sq]; simp [Units.val_inv_eq_inv_val]; field_simp [hs_ne]
      · change ((s_unit ^ (-1 : ℤ) : ℂˣ) : ℂ) * ((((s_unit⁻¹ : ℂˣ) : ℂ) ^ 3) * w) = x ^ 2 * w
        rw [← hs_sq]; simp [Units.val_inv_eq_inv_val]; field_simp [hs_ne]
      · change ((s_unit ^ (-3 : ℤ) : ℂˣ) : ℂ) * ((((s_unit⁻¹ : ℂˣ) : ℂ) ^ 3) * w) = x ^ 3 * w
        rw [← hs_sq]; simp [Units.val_inv_eq_inv_val]; field_simp [hs_ne]
    have hz_lt1 (i : Fin 4) : ‖(trivialInducing4 v i : ℂ) * z‖ < 1 := by
      rw [hαz i, norm_mul]
      calc ‖x ^ i.val‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hxn_le1 i.val) (norm_nonneg w)
        _ < 1 := by simpa using hw_lt1
    have hH := hasSum_eval_hsymmLaurent4 (trivialInducing4 v) z hz_lt1
    have hprod_eq :
        (∏ i : Fin 4, (1 - (trivialInducing4 v i : ℂ) * z)⁻¹) =
        ((1 - w)⁻¹ * ((1 - x * w)⁻¹ * ((1 - x ^ 2 * w)⁻¹ * (1 - x ^ 3 * w)⁻¹))) := by
      rw [Fin.prod_univ_four, hαz 0, hαz 1, hαz 2, hαz 3]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
      change (1 - w)⁻¹ * (1 - x * w)⁻¹ * (1 - x ^ 2 * w)⁻¹ * (1 - x ^ 3 * w)⁻¹ = _
      ring
    rw [hprod_eq] at hH
    have hc_sum : HasSum (fun n : ℕ => c_seq n * w ^ n)
        ((1 - w)⁻¹ * ((1 - x * w)⁻¹ * ((1 - x ^ 2 * w)⁻¹ * (1 - x ^ 3 * w)⁻¹))) := by
      refine hH.congr_fun fun n => ?_
      dsimp [c_seq, z]
      rw [mul_pow, ← pow_mul]
      ring
    exact ⟨_, hc_sum, hSumB₃ w hw_lt1⟩
  have hk_eq := hc_eq_B₃ k
  have hs_ne : (s_unit : ℂ) ≠ 0 := Units.ne_zero s_unit
  have heval :
      evaluateSymmetricLaurent (trivialInducing4 v) (hsymmLaurent4 k) =
        ((s_unit : ℂ) ^ (3 * k)) * B₃ k := by
    dsimp [c_seq] at hk_eq
    rw [← hk_eq, Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hs_ne), one_mul]
  rw [heval]
  congr 1
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc,
      Finset.prod_insert (by decide),
      Finset.prod_insert (by decide),
      Finset.prod_singleton]
  have hzpow (m : ℕ) : (v.asIdeal.absNorm : ℂ) ^ (-(m : ℤ)) = x ^ m := by
    change q ^ (-(m : ℤ)) = x ^ m
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  rw [hzpow (k + 1), hzpow (k + 2), hzpow (k + 3), hzpow 1, hzpow 2, hzpow 3, pow_one]
  dsimp [B₃, B₂, B₁]
  ring

/-- **Complete Clause (2) of `Claim.gl4_beyond_endoscopy_isolation`**:
All five local spherical Hecke Satake and operator-trace identities hold at every finite place `v`
of `ℚ` and every degree `k : ℕ`. -/
theorem clause2_finitePlaceHecke_identities :
    ∀ (v : FinPlace ℚ) (k : ℕ),
      let q : ℂ := (v.asIdeal.absNorm : ℂ)
      finitePlaceNormalizedSatake 3 v (detShellHeckeOperator4 v k) = hsymmLaurent4 k ∧
      localTrivialTrace4 v (detShellHeckeOperator4 v k) =
        ((residueCardSqrt v : ℂ) ^ (3 * k)) *
          ∏ j ∈ Finset.Icc 1 3,
            (1 - q ^ (-((k + j : ℕ) : ℤ))) / (1 - q ^ (-(j : ℤ))) ∧
      localPrincipalSeriesTrace4 v (detShellHeckeOperator4 v k) =
        (Nat.choose (k + 3) 3 : ℂ) ∧
      localTrivialTrace4 v 1 = 1 ∧
      localPrincipalSeriesTrace4 v 1 = 1 :=
  fun v k =>
    ⟨finitePlaceNormalizedSatake_detShellHeckeOperator4 v k,
     localTrivialTrace4_detShell v k,
     localPrincipalSeriesTrace4_detShell v k,
     localTrivialTrace4_one v,
     localPrincipalSeriesTrace4_one v⟩

/-- **Clause (5) global trace multipliability & evaluation for `1_{GL_4}`**: -/
theorem multipliable_and_tprod_localTrivialTrace4 (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Multipliable (fun v : FinPlace ℚ => localTrivialTrace4 v (beLocalHecke4 p hp k v)) ∧
    (∏' v : FinPlace ℚ, localTrivialTrace4 v (beLocalHecke4 p hp k v)) =
      localTrivialTrace4 (ratPlaceOfPrime p hp)
        (detShellHeckeOperator4 (ratPlaceOfPrime p hp) k) := by
  let vp := ratPlaceOfPrime p hp
  have hsingle : ∀ v : FinPlace ℚ, v ≠ vp →
      localTrivialTrace4 v (beLocalHecke4 p hp k v) = 1 := by
    intro v hv
    unfold beLocalHecke4
    rw [ite_eq_right hv, localTrivialTrace4_one]
  have hhas : HasProd (fun v : FinPlace ℚ => localTrivialTrace4 v (beLocalHecke4 p hp k v))
      (localTrivialTrace4 vp (beLocalHecke4 p hp k vp)) :=
    hasProd_single vp hsingle
  have hvp : beLocalHecke4 p hp k vp = detShellHeckeOperator4 vp k := by
    unfold beLocalHecke4; exact ite_eq_left rfl
  rw [hvp] at hhas
  exact ⟨hhas.multipliable, hhas.tprod_eq⟩

/-- **Clause (5) global trace multipliability & evaluation for `ξ_{GL_4}`**: -/
theorem multipliable_and_tprod_localPrincipalSeriesTrace4 (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Multipliable (fun v : FinPlace ℚ => localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v)) ∧
    (∏' v : FinPlace ℚ, localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v)) =
      (Nat.choose (k + 3) 3 : ℂ) := by
  let vp := ratPlaceOfPrime p hp
  have hsingle : ∀ v : FinPlace ℚ, v ≠ vp →
      localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v) = 1 := by
    intro v hv
    unfold beLocalHecke4
    rw [ite_eq_right hv, localPrincipalSeriesTrace4_one]
  have hhas : HasProd (fun v : FinPlace ℚ => localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v))
      (localPrincipalSeriesTrace4 vp (beLocalHecke4 p hp k vp)) :=
    hasProd_single vp hsingle
  have hvp : beLocalHecke4 p hp k vp = detShellHeckeOperator4 vp k := by
    unfold beLocalHecke4; exact ite_eq_left rfl
  rw [hvp, localPrincipalSeriesTrace4_detShell vp k] at hhas
  exact ⟨hhas.multipliable, hhas.tprod_eq⟩

end
end TruthMines.Results.GL4BeyondEndoscopy
