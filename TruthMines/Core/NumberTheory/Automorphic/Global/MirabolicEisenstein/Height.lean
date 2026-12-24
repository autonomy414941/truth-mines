/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowFourier
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Uniform idelic height bounds for vector Schwartz–Bruhat functions

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
/-- Right row-scaling factors through idelic dilation followed by matrix action:
`rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x)`. -/
theorem rowScaleRight_decomp {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t g x = rowScaleRight 1 g (rowScaleRight t 1 x) := by
  funext j
  have h1 : rowScaleRight t 1 x = fun i => Idele.toAdele t * x i := by
    funext i
    simp [rowScaleRight, Matrix.vecMul, dotProduct, Matrix.one_apply]
  rw [h1]
  simp only [rowScaleRight, map_one, one_mul, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `rationalGL n K γ` inside `rowScaleRight` translates into
right multiplication of the rational row vector `ξ : Fin n → K` by `γ.val`. -/
theorem rowScaleRight_rationalGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K)
    (ξ : Fin n → K) :
    rowScaleRight t (rationalGL n K γ * g) (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K (ξ ᵥ* γ.val)) := by
  funext j
  simp only [rowScaleRight, Units.val_mul, ← Matrix.vecMul_vecMul]
  congr 1
  have h1 : diagVec (Fin n) K ξ ᵥ* (rationalGL n K γ).val = diagVec (Fin n) K (ξ ᵥ* γ.val) := by
    funext k
    simp only [Matrix.vecMul, dotProduct, diagVec, rationalGL_apply, _root_.map_sum, map_mul]
  rw [h1]

/-- Multiplying the idele `t` by a principal idele `Idele.diag a` scales the rational
row vector `ξ : Fin n → K` by `(a : K)`. -/
theorem rowScaleRight_mul_diag {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t : Idele K) (a : Kˣ) (g : AdelicGL n K) (ξ : Fin n → K) :
    rowScaleRight (t * Idele.diag a) g (diagVec (Fin n) K ξ) =
      rowScaleRight t g (diagVec (Fin n) K ((a : K) • ξ)) := by
  funext j
  simp only [rowScaleRight, map_mul, Idele.toAdele_diag, Matrix.vecMul, dotProduct, diagVec,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Left multiplication by `scalarAdelicGL n c` inside `rowScaleRight` shifts the idele `t`
to `c * t`. -/
theorem rowScaleRight_scalarAdelicGL_mul {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (t c : Idele K) (g : AdelicGL n K) (x : Fin n → Adele K) :
    rowScaleRight t (scalarAdelicGL n c * g) x = rowScaleRight (c * t) g x := by
  funext j
  have hsc : x ᵥ* (scalarAdelicGL n c).val = fun i => Idele.toAdele c * x i := by
    funext i
    change ∑ k : Fin n, x k * Matrix.diagonal (fun _ => Idele.toAdele c) k i = _
    simp [Matrix.diagonal_apply, mul_comm]
  unfold rowScaleRight
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, hsc, map_mul]
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For every idele `u : Idele K`, the adelic height of `Idele.toAdele u` dominates
`Idele.moduleCharacter u`. -/
theorem moduleCharacter_le_height_toAdele {K : Type*} [Field K] [NumberField K]
    (u : Idele K) :
    Idele.moduleCharacter u ≤ (Idele.toAdele u).height := by
  have hfin_u : Function.HasFiniteMulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) :=
    Idele.finite_moduleCharacter u
  have hfin_h : Function.HasFiniteMulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) :=
    Adele.finite_height (Idele.toAdele u)
  let S : Finset (Place K) := hfin_u.toFinset ∪ hfin_h.toFinset
  have hu_sub : Function.mulSupport
      (fun v : Place K => v.moduleCharacter ((u v : v.Completionˣ) : v.Completion)) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_u.mem_toFinset.mpr hv))
  have hh_sub : Function.mulSupport
      (fun v : Place K => max 1 (v.moduleCharacter ((Idele.toAdele u) v))) ⊆
        (S : Set (Place K)) :=
    fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_h.mem_toFinset.mpr hv))
  rw [Idele.moduleCharacter_def u, Adele.height,
    finprod_eq_prod_of_mulSupport_subset _ hu_sub,
    finprod_eq_prod_of_mulSupport_subset _ hh_sub]
  exact Finset.prod_le_prod₀ (s := S)
    (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => le_max_right 1 _

/-- Uniform geometry-of-numbers lattice-sum bound for `Adele.decay`:
there exists `K₀ ≥ 0` such that for every idele `t ∈ 𝔸_K^×` with `|t|_{𝔸_K} ≥ 1`,
`∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ K₀`. -/
theorem tsum_adele_decay_idele_le (K : Type*) [Field K] [NumberField K] :
    ∃ K₀ ≥ 0, ∀ t : Idele K, 1 ≤ Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K₀ := by
  let U_open (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.ball (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let U_comp (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.closedBall (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let B₀ : Set (Adele K) := Adele.pi U_open
  let B_bar : Set (Adele K) := Adele.pi U_comp
  have hB_open : IsOpen B₀ := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · dsimp only [U_open]
      split_ifs
      · exact Metric.isOpen_ball
      · exact Place.isOpen_subring v
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_open, hv]
  have hB_bar_comp : IsCompact B_bar := by
    refine Adele.isCompact_pi (fun v => ?_) ?_
    · dsimp only [U_comp]
      split_ifs with hv
      · exact isCompact_closedBall 0 (1 / 2)
      · exact Place.isCompact_subring v hv
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_comp, hv]
  have hB_sub : B₀ ⊆ B_bar := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    intro v
    specialize hy v
    dsimp only [U_open, U_comp] at hy ⊢
    split_ifs at hy ⊢
    · exact Metric.ball_subset_closedBall hy
    · exact hy
  have h0_mem : (0 : Adele K) ∈ B₀ := by
    rw [Adele.mem_pi]
    intro v
    dsimp only [U_open]
    split_ifs
    · exact Metric.mem_ball_self (by norm_num)
    · exact v.subring.zero_mem
  have hμ_pos : 0 < (Adele.dx K) B₀ :=
    hB_open.measure_pos (Adele.dx K) ⟨0, h0_mem⟩
  have hμ_lt_top : (Adele.dx K) B₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB_sub) hB_bar_comp.measure_lt_top
  have hvol_pos : 0 < (Adele.dx K).real B₀ :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
  have hy_height : ∀ y ∈ B₀, y.height = 1 := by
    intro y hy
    rw [Adele.mem_pi] at hy
    have hmc_one : ∀ v : Place K, max 1 (v.moduleCharacter (y v)) = 1 := by
      intro v
      apply max_eq_left
      apply Place.mc_le_one v
      have hyv := hy v
      dsimp only [U_open] at hyv
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hyv
        linarith
      · cases v with
        | inf w => exact absurd (Place.isInf_inf w) hinf
        | fin w =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hyv
          exact (Place.mem_subring_fin w _).mp hyv
    simp [Adele.height, hmc_one]
  obtain ⟨C_dec, hC_dec_nn, hdec_bd⟩ := Adele.decay_add_bound K
  let C₁ : ℝ := max C_dec 1
  have hC₁_pos : 0 < C₁ ^ 3 := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 3
  have hdec_lower : ∀ (x : Adele K), ∀ y ∈ B₀, x.decay ≤ C₁ ^ 3 * (x + y).decay := by
    intro x y hy
    have h1 := hdec_bd (x + y) (-y)
    rw [add_neg_cancel_right, Adele.height_neg, hy_height y hy, mul_one] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC_dec_nn (le_max_left _ _) 3) (Adele.decay_nonneg _))
  let I_dec : ℝ := ∫ z : Adele K, z.decay ∂Adele.dx K
  have hI_dec_nn : 0 ≤ I_dec :=
    integral_nonneg fun z => Adele.decay_nonneg z
  let K_strict : ℝ := (C₁ ^ 3 * I_dec) / (Adele.dx K).real B₀
  have hstrict : ∀ t : Idele K, 1 < Idele.moduleCharacter t →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
    intro t ht
    let U_tr (β : K) : Set (Adele K) :=
      (fun y => Idele.toAdele t * algebraMap K (Adele K) β + y) '' B₀
    have hU_pre : ∀ β : K, U_tr β =
        (fun z => -(Idele.toAdele t * algebraMap K (Adele K) β) + z) ⁻¹' B₀ := by
      intro β
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hz
        refine ⟨-(Idele.toAdele t * algebraMap K (Adele K) β) + z, hz, ?_⟩
        abel_nf
    have hU_meas : ∀ β : K, MeasurableSet (U_tr β) := by
      intro β
      rw [hU_pre β]
      exact hB_open.measurableSet.preimage (measurable_const.add measurable_id)
    have hU_vol : ∀ β : K, (Adele.dx K).real (U_tr β) = (Adele.dx K).real B₀ := by
      intro β
      simp only [measureReal_def, hU_pre β, measure_preimage_add]
    have hU_disj : Pairwise fun β₁ β₂ : K => Disjoint (U_tr β₁) (U_tr β₂) := by
      intro β₁ β₂ hne
      rw [Set.disjoint_left]
      rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
      let γ : Kˣ := Units.mk0 (β₁ - β₂) (sub_ne_zero.mpr hne)
      have hz_eq : Idele.toAdele (t * Idele.diag γ) = y₂ - y₁ := by
        dsimp only at h2
        rw [map_mul, Idele.toAdele_diag]
        change Idele.toAdele t * algebraMap K (Adele K) (β₁ - β₂) = y₂ - y₁
        rw [map_sub, mul_sub]
        calc Idele.toAdele t * algebraMap K (Adele K) β₁ -
              Idele.toAdele t * algebraMap K (Adele K) β₂
            = (Idele.toAdele t * algebraMap K (Adele K) β₁ + y₁) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by abel
          _ = (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₂) -
              (Idele.toAdele t * algebraMap K (Adele K) β₂ + y₁) := by rw [← h2]
          _ = y₂ - y₁ := by abel
      have hmc_le_one : ∀ v : Place K,
          v.moduleCharacter ((t * Idele.diag γ) v : v.Completion) ≤ 1 := by
        intro v
        have hv_eq : (((t * Idele.diag γ) v : v.Completionˣ) : v.Completion) = y₂ v - y₁ v := by
          have h := congrArg (Adele.eval v) hz_eq
          simpa using h
        rw [hv_eq]
        apply Place.mc_le_one v
        rw [Adele.mem_pi] at hy₁ hy₂
        have h1v := hy₁ v
        have h2v := hy₂ v
        dsimp only [U_open] at h1v h2v
        by_cases hinf : v.IsInf
        · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at h1v h2v
          calc ‖y₂ v - y₁ v‖ ≤ ‖y₂ v‖ + ‖y₁ v‖ := norm_sub_le _ _
            _ ≤ 1 := by linarith
        · cases v with
          | inf w => exact absurd (Place.isInf_inf w) hinf
          | fin w =>
            simp only [Place.not_isInf_fin, ↓reduceIte] at h1v h2v
            exact (Place.mem_subring_fin w _).mp ((Place.fin w).subring.sub_mem h2v h1v)
      have hprod_le : Idele.moduleCharacter (t * Idele.diag γ) ≤ 1 := by
        have hfin := Idele.finite_moduleCharacter (t * Idele.diag γ)
        rw [Idele.moduleCharacter_def, finprod_eq_prod_of_mulSupport_subset _
          (fun v hv => Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hv))]
        exact Finset.prod_le_one₀ (s := hfin.toFinset)
          (fun v _ => Place.moduleCharacter_nonneg v _) fun v _ => hmc_le_one v
      rw [map_mul, Idele.moduleCharacter_diag, mul_one] at hprod_le
      exact (not_lt_of_ge hprod_le) ht
    have hfin_sum : ∀ F : Finset K,
        (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤ K_strict := by
      intro F
      have hterm : ∀ β ∈ F,
          (Adele.dx K).real B₀ * (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
            C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K := by
        intro β _
        rw [← hU_vol β]
        have hconst : (Adele.dx K).real (U_tr β) *
            (Idele.toAdele t * algebraMap K (Adele K) β).decay =
              ∫ _z in U_tr β, (Idele.toAdele t * algebraMap K (Adele K) β).decay ∂Adele.dx K := by
          rw [setIntegral_const, smul_eq_mul]
        rw [hconst, ← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_const (by
          rw [hU_pre β, measure_preimage_add]
          exact hμ_lt_top.ne))
          (Adele.integrable_decay.integrableOn.const_mul (C₁ ^ 3))
          (hU_meas β) fun z hz => ?_
        rcases hz with ⟨y, hy, rfl⟩
        exact hdec_lower _ y hy
      have hsum_le :
          (Adele.dx K).real B₀ *
              (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
            C₁ ^ 3 * I_dec := by
        rw [Finset.mul_sum]
        calc ∑ β ∈ F, (Adele.dx K).real B₀ *
                (Idele.toAdele t * algebraMap K (Adele K) β).decay
            ≤ ∑ β ∈ F, C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              Finset.sum_le_sum hterm
          _ = C₁ ^ 3 * ∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K :=
              (Finset.mul_sum _ _ _).symm
          _ = C₁ ^ 3 * ∫ z in (⋃ β ∈ F, U_tr β), z.decay ∂Adele.dx K := by
              congr 1
              symm
              exact integral_biUnion_finset F (fun β _ => hU_meas β)
                (hU_disj.set_pairwise ↑F) (fun β _ => Adele.integrable_decay.integrableOn)
          _ ≤ C₁ ^ 3 * I_dec := by
              refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
              exact setIntegral_le_integral Adele.integrable_decay
                (.of_forall fun z => Adele.decay_nonneg z)
      exact (le_div_iff₀' hvol_pos).mpr hsum_le
    have hsum : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
      summable_of_sum_le (fun β => Adele.decay_nonneg _) hfin_sum
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩
  obtain ⟨a₀, ha₀_mod, _⟩ := Thesis.Tate.exists_exp (1 : CFT.Hecke K) 1
  let H₀ : ℝ := (Idele.toAdele a₀).height ^ 3
  have hH₀_nn : 0 ≤ H₀ := pow_nonneg (Adele.height_pos _).le 3
  refine ⟨H₀ * K_strict, mul_nonneg hH₀_nn
    (div_nonneg (mul_nonneg hC₁_pos.le hI_dec_nn) hvol_pos.le), fun t ht => ?_⟩
  have ha₀t : 1 < Idele.moduleCharacter (a₀ * t) := by
    rw [map_mul, ha₀_mod]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith [ht, hexp]
  obtain ⟨hsum_at, htsum_at⟩ := hstrict (a₀ * t) ha₀t
  have hpt : ∀ β : K,
      (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
        H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay := by
    intro β
    have hmul_h : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ≤
        (Idele.toAdele a₀).height * (Idele.toAdele t * algebraMap K (Adele K) β).height := by
      rw [map_mul, mul_assoc]
      exact Adele.height_mul (Idele.toAdele a₀) (Idele.toAdele t * algebraMap K (Adele K) β)
    have hpow : (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 ≤
        H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := by
      calc (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3
          ≤ ((Idele.toAdele a₀).height *
              (Idele.toAdele t * algebraMap K (Adele K) β).height) ^ 3 :=
            pow_le_pow_left₀ (Adele.height_pos _).le hmul_h 3
        _ = H₀ * (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 := mul_pow _ _ 3
    have hp1 : 0 < (Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    have hp2 : 0 < (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3 :=
      pow_pos (Adele.height_pos _) 3
    change ((Idele.toAdele t * algebraMap K (Adele K) β).height ^ 3)⁻¹ ≤
      H₀ * ((Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).height ^ 3)⁻¹
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2, one_mul]
    exact hpow
  have hsum_t : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
    Summable.of_nonneg_of_le (fun β => Adele.decay_nonneg _) hpt (hsum_at.mul_left H₀)
  refine ⟨hsum_t, ?_⟩
  calc (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay)
      ≤ ∑' β : K, H₀ * (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        hsum_t.tsum_le_tsum hpt (hsum_at.mul_left H₀)
    _ = H₀ * ∑' β : K, (Idele.toAdele (a₀ * t) * algebraMap K (Adele K) β).decay :=
        tsum_mul_left
    _ ≤ H₀ * K_strict := mul_le_mul_of_nonneg_left htsum_at hH₀_nn

end TruthMines.Core.NumberTheory.Automorphic.Global
