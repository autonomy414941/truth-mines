/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TruthMines.SquarefreeSmallConductorConverse.NewformTrace

/-!
# Composite Squarefree Level `N = 15` Newform Witness (`η(z) η(3z) η(5z) η(15z)`)

This module constructs an unconditional composite-level newform witness at squarefree level
`N = 15 = 3 · 5` and weight `k = 2 = 2 · 1` (`⌊√15⌋ = 3`), given by the Dedekind eta product
`F₁₅(z) = η(z) η(3z) η(5z) η(15z) ∈ S₂^{new}(Γ₀(15))`:

1. `eta15CuspForm : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2`, satisfying all `2² = 4` canonical
   Atkin–Lehner involution equations with prime signs `η₁₅(3) = +1`, `η₁₅(5) = -1`
   (`extendSign η₁₅ 15 = -1`), leading Fourier coefficient `A₁₅(1) = 1`, and `eta15CuspForm ≠ 0`.
2. `cuspForm_level15_weight2_eq_smul`: `S₂(Γ₀(15))` is `1`-dimensional and spanned by
   `eta15CuspForm`, proved from `ModularForm.eq_const_of_weight_zero` via division by the
   nowhere-vanishing cusp form `eta15`.
3. `isDegreeTwoEulerProduct_A15 : IsDegreeTwoEulerProduct 15 1 A₁₅ η₁₅`, establishing full Hecke
   multiplicativity at all unramified and ramified primes (`A₁₅(3) = -1`, `A₁₅(5) = +1`).
4. `quadCharMod3 : DirichletCharacter ℂ 3` and `quadCharMod3_isPrimitive`, providing an explicit
   primitive Dirichlet character at conductor `q* = 3 ≤ ⌊√15⌋ = 3` sharing the prime `3` with
   `N = 15` (`gcd(q*, N) = 3 > 1`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset Filter Function UpperHalfPlane ModularForm SlashInvariantForm
  Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint Asymptotics
open scoped ModularForm MatrixGroups Topology Manifold Pointwise

namespace TruthMines.SquarefreeSmallConductorConverse

section Eta15Basics

/-- Complex-plane avatar `η(z) η(3z) η(5z) η(15z)` of the weight-`2`, level-`15` newform. -/
def eta15C (z : ℂ) : ℂ :=
  ModularForm.eta z * ModularForm.eta (3 * z) * ModularForm.eta (5 * z) * ModularForm.eta (15 * z)

/-- Upper-half-plane restriction `F₁₅(z) = η(z) η(3z) η(5z) η(15z)`. -/
def eta15 (z : ℍ) : ℂ := eta15C (z : ℂ)

lemma mul_nat_mem_upperHalfPlaneSet {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (m : ℂ) * z ∈ upperHalfPlaneSet := by
  change 0 < ((m : ℂ) * z).im
  have hz' : 0 < z.im := hz
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  simpa [Complex.mul_im] using mul_pos hm' hz'

lemma eta15C_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : eta15C z ≠ 0 := by
  dsimp [eta15C]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ModularForm.eta_ne_zero hz) ?_) ?_) ?_
  · simpa using ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 3) hz)
  · simpa using ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 5) hz)
  · simpa using ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 15) hz)

lemma eta15_ne_zero (z : ℍ) : eta15 z ≠ 0 :=
  eta15C_ne_zero z.2

lemma differentiableAt_eta_mul_const (m : ℕ) (hm : 0 < m) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((m : ℂ) * w)) z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
    (mul_nat_mem_upperHalfPlaneSet hm hz)).comp z (differentiableAt_id.const_mul (m : ℂ))

lemma differentiableAt_eta15C {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ eta15C z := by
  have h1 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have h3 : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (3 * w)) z := by
    simpa using differentiableAt_eta_mul_const 3 (by decide) hz
  have h5 : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (5 * w)) z := by
    simpa using differentiableAt_eta_mul_const 5 (by decide) hz
  have h15 : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (15 * w)) z := by
    simpa using differentiableAt_eta_mul_const 15 (by decide) hz
  exact ((h1.mul h3).mul h5).mul h15

lemma eta15_mdifferentiable : MDiff eta15 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := eta15C)
    (fun z hz => (differentiableAt_eta15C hz).differentiableWithinAt) (fun z hz => ?_)
  simp [eta15, ofComplex_apply_of_im_pos hz]

/-- Infinite-product factorization of `eta15C` on `ℂ`: since `(1 + 3 + 5 + 15) / 24 = 1`, the four
fractional `q^{m/24}` prefactors combine into `q = exp(2π i z)`. -/
lemma eta15C_eq_q_prod (z : ℂ) :
    eta15C z = Periodic.qParam 1 z *
      ((∏' n : ℕ, (1 - ModularForm.eta_q n z)) *
       (∏' n : ℕ, (1 - ModularForm.eta_q n (3 * z))) *
       (∏' n : ℕ, (1 - ModularForm.eta_q n (5 * z))) *
       (∏' n : ℕ, (1 - ModularForm.eta_q n (15 * z)))) := by
  dsimp [eta15C, ModularForm.eta]
  have hq : Periodic.qParam 24 z * Periodic.qParam 24 (3 * z) *
      Periodic.qParam 24 (5 * z) * Periodic.qParam 24 (15 * z) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (Periodic.qParam 24 z * ∏' n, (1 - ModularForm.eta_q n z)) *
        (Periodic.qParam 24 (3 * z) * ∏' n, (1 - ModularForm.eta_q n (3 * z))) *
        (Periodic.qParam 24 (5 * z) * ∏' n, (1 - ModularForm.eta_q n (5 * z))) *
        (Periodic.qParam 24 (15 * z) * ∏' n, (1 - ModularForm.eta_q n (15 * z)))
    _ = (Periodic.qParam 24 z * Periodic.qParam 24 (3 * z) *
          Periodic.qParam 24 (5 * z) * Periodic.qParam 24 (15 * z)) *
        ((∏' n, (1 - ModularForm.eta_q n z)) *
         (∏' n, (1 - ModularForm.eta_q n (3 * z))) *
         (∏' n, (1 - ModularForm.eta_q n (5 * z))) *
         (∏' n, (1 - ModularForm.eta_q n (15 * z)))) := by ring
    _ = _ := by rw [hq]

lemma eta15C_periodic_int (r : ℤ) (z : ℂ) : eta15C (z + (r : ℂ)) = eta15C z := by
  have hq1 : ∀ (m : ℕ), Periodic.qParam 1 ((m : ℂ) * (z + (r : ℂ))) =
      Periodic.qParam 1 ((m : ℂ) * z) := by
    intro m
    simp only [Periodic.qParam, Complex.ofReal_one, div_one]
    have hex : 2 * ↑Real.pi * Complex.I * ((m : ℂ) * (z + (r : ℂ))) =
        2 * ↑Real.pi * Complex.I * ((m : ℂ) * z) +
          ((m : ℤ) * r : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [hex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have heta_q : ∀ (m : ℕ) (n : ℕ),
      ModularForm.eta_q n ((m : ℂ) * (z + (r : ℂ))) = ModularForm.eta_q n ((m : ℂ) * z) := by
    intro m n
    simp only [ModularForm.eta_q, hq1 m]
  rw [eta15C_eq_q_prod, eta15C_eq_q_prod]
  have h1 := hq1 1; simp only [Nat.cast_one, one_mul] at h1
  have hq_1 := fun n => heta_q 1 n; simp only [Nat.cast_one, one_mul] at hq_1
  have hq_3 := fun n => heta_q 3 n; simp only [Nat.cast_ofNat] at hq_3
  have hq_5 := fun n => heta_q 5 n; simp only [Nat.cast_ofNat] at hq_5
  have hq_15 := fun n => heta_q 15 n; simp only [Nat.cast_ofNat] at hq_15
  simp only [h1, hq_1, hq_3, hq_5, hq_15]

lemma eta15_slash_transGL_int (r : ℤ) :
    eta15 ∣[(2 : ℤ)] transGL (r : ℝ) = eta15 := by
  ext τ
  rw [slash_apply_of_det_eq_one (transGL_det (r : ℝ))]
  have hdet : 0 < (transGL (r : ℝ)).det.val := by rw [transGL_det]; exact zero_lt_one
  have hdenom : denom (transGL (r : ℝ)) τ = 1 := by simp [denom, transGL]
  have hsmul : ((transGL (r : ℝ) • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
    rw [coe_smul_of_det_pos hdet, hdenom, div_one]
    dsimp [num, transGL]
    simp
  rw [hdenom, _root_.one_zpow, mul_one]
  change eta15C ((transGL (r : ℝ) • τ : ℍ) : ℂ) = eta15C (τ : ℂ)
  rw [hsmul, eta15C_periodic_int r (τ : ℂ)]

lemma eta15_slash_neg_one :
    eta15 ∣[(2 : ℤ)] (-1 : GL (Fin 2) ℝ) = eta15 := by
  ext τ
  have hdet1 : (-1 : GL (Fin 2) ℝ).det.val = 1 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  rw [slash_apply_of_det_eq_one hdet1]
  have hdenom : denom (-1 : GL (Fin 2) ℝ) τ = -1 := by simp [denom]
  have hsmul : ((-1 : GL (Fin 2) ℝ) • τ : ℍ) = τ := by
    ext
    rw [coe_smul_of_det_pos (by rw [hdet1]; exact zero_lt_one), hdenom]
    dsimp [num]; simp
  rw [hsmul, hdenom]
  norm_num

lemma tendsto_atImInfty_eta_tprod_mul (m : ℕ) (hm : 0 < m) :
    Tendsto (fun z : ℍ => ∏' n : ℕ, (1 - ModularForm.eta_q n ((m : ℂ) * (z : ℂ))))
      atImInfty (𝓝 1) := by
  have htprod : Tendsto (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
      (f := fun (q : ℂ) (n : ℕ) => -q ^ (n + 1)) (bound := fun n => (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
    simp_rw [sub_eq_add_neg]
    refine this
      (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
      (fun k => by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
  have hqm : Tendsto (fun z : ℍ => Periodic.qParam 1 ((m : ℂ) * (z : ℂ))) atImInfty (𝓝 0) := by
    have hpow := (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one).pow m
    rw [zero_pow hm.ne'] at hpow
    refine hpow.congr (fun z => ?_)
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; ring
  exact (htprod.comp hqm).congr (fun z => by simp [ModularForm.eta_q])

lemma tendsto_atImInfty_eta15_factor :
    Tendsto (fun z : ℍ =>
      (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ))) *
      (∏' n : ℕ, (1 - ModularForm.eta_q n (3 * (z : ℂ)))) *
      (∏' n : ℕ, (1 - ModularForm.eta_q n (5 * (z : ℂ)))) *
      (∏' n : ℕ, (1 - ModularForm.eta_q n (15 * (z : ℂ))))) atImInfty (𝓝 1) := by
  have h1 : Tendsto (fun z : ℍ => ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)))
      atImInfty (𝓝 1) := by
    simpa using tendsto_atImInfty_eta_tprod_mul 1 Nat.one_pos
  have h3 : Tendsto (fun z : ℍ => ∏' n : ℕ, (1 - ModularForm.eta_q n (3 * (z : ℂ))))
      atImInfty (𝓝 1) := by
    simpa using tendsto_atImInfty_eta_tprod_mul 3 (by decide)
  have h5 : Tendsto (fun z : ℍ => ∏' n : ℕ, (1 - ModularForm.eta_q n (5 * (z : ℂ))))
      atImInfty (𝓝 1) := by
    simpa using tendsto_atImInfty_eta_tprod_mul 5 (by decide)
  have h15 : Tendsto (fun z : ℍ => ∏' n : ℕ, (1 - ModularForm.eta_q n (15 * (z : ℂ))))
      atImInfty (𝓝 1) := by
    simpa using tendsto_atImInfty_eta_tprod_mul 15 (by decide)
  simpa using ((h1.mul h3).mul h5).mul h15

lemma eta15_isZeroAtImInfty : IsZeroAtImInfty eta15 := by
  change Tendsto (fun z : ℍ => eta15C (z : ℂ)) atImInfty (𝓝 0)
  apply Tendsto.congr (fun z : ℍ => (eta15C_eq_q_prod (z : ℂ)).symm)
  rw [show (0 : ℂ) = 0 * 1 by ring]
  exact (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one).mul tendsto_atImInfty_eta15_factor

lemma exp_isBigO_eta15 : (fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im)) =O[atImInfty] eta15 := by
  refine .of_bound 2 ?_
  have hprod := tendsto_atImInfty_eta15_factor.eventually
    (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hprod] with τ hτ
  change ‖Real.exp (-2 * Real.pi * τ.im)‖ ≤ 2 * ‖eta15C (τ : ℂ)‖
  rw [eta15C_eq_q_prod, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq_norm : ‖Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
    simp [Periodic.qParam, Complex.norm_exp]
  rw [← hq_norm]
  set P : ℂ :=
    (∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (3 * (τ : ℂ)))) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (5 * (τ : ℂ)))) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (15 * (τ : ℂ))))
  have hP_bound : (1 / 2 : ℝ) ≤ ‖P‖ := by
    have hsub : ‖P - 1‖ < 1 / 2 := by rwa [Complex.dist_eq] at hτ
    have h1 := norm_sub_norm_le 1 P
    rw [norm_one, norm_sub_rev] at h1
    linarith
  nlinarith [norm_nonneg (Periodic.qParam 1 (τ : ℂ))]

lemma eta15_cuspFunction_eqOn :
    Set.EqOn (cuspFunction 1 eta15)
      (fun q : ℂ => q *
        ((∏' n : ℕ, (1 - q ^ (n + 1))) *
         (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) *
         (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1))) *
         (∏' n : ℕ, (1 - (q ^ 15) ^ (n + 1)))))
      (Metric.ball 0 1) := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [UpperHalfPlane.cuspFunction]
    simpa using Periodic.cuspFunction_zero_of_zero_at_inf one_pos
      eta15_isZeroAtImInfty.zero_at_infty_comp_ofComplex
  · have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    have hqm : ∀ m : ℕ, Periodic.qParam 1 ((m : ℂ) * Periodic.invQParam 1 q) = q ^ m := by
      intro m
      have h1 : Periodic.qParam 1 ((m : ℂ) * Periodic.invQParam 1 q) =
          (Periodic.qParam 1 (Periodic.invQParam 1 q)) ^ m := by
        simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [h1, Periodic.qParam_right_inv one_ne_zero hq0]
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0, Function.comp_apply,
      ofComplex_apply_of_im_pos him, eta15, eta15C_eq_q_prod,
      Periodic.qParam_right_inv one_ne_zero hq0, ModularForm.eta_q]
    have h3 := hqm 3; simp only [Nat.cast_ofNat] at h3
    have h5 := hqm 5; simp only [Nat.cast_ofNat] at h5
    have h15 := hqm 15; simp only [Nat.cast_ofNat] at h15
    simp only [h3, h5, h15]

lemma eta15_qExpansion_coeff_one : (qExpansion 1 eta15).coeff 1 = 1 := by
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hdiff_pow : ∀ m : ℕ, 0 < m →
      DifferentiableOn ℂ (fun q : ℂ => ∏' n : ℕ, (1 - (q ^ m) ^ (n + 1))) (Metric.ball 0 1) := by
    intro m hm
    refine ModularForm.differentiableOn_tprod_one_sub_pow.comp (f := fun q : ℂ => q ^ m)
      (fun q _ => (differentiableAt_pow m).differentiableWithinAt) (fun q hq => ?_)
    simp only [Metric.mem_ball, dist_zero_right] at hq ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  set F_prod : ℂ → ℂ := fun q =>
    (∏' n : ℕ, (1 - q ^ (n + 1))) *
    (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) *
    (∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1))) *
    (∏' n : ℕ, (1 - (q ^ 15) ^ (n + 1)))
  have hF_diff : DifferentiableWithinAt ℂ F_prod (Metric.ball 0 1) 0 := by
    have h1 := ModularForm.differentiableOn_tprod_one_sub_pow 0 hmem
    have h3 := hdiff_pow 3 (by decide) 0 hmem
    have h5 := hdiff_pow 5 (by decide) 0 hmem
    have h15 := hdiff_pow 15 (by decide) 0 hmem
    exact ((h1.fun_mul h3).fun_mul h5).fun_mul h15
  have hF0 : F_prod 0 = 1 := by
    dsimp [F_prod]
    simp [zero_pow]
  calc (qExpansion 1 eta15).coeff 1
    _ = derivWithin (cuspFunction 1 eta15) (Metric.ball 0 1) 0 := by
        simp [qExpansion_coeff, ← derivWithin_of_isOpen Metric.isOpen_ball hmem]
    _ = derivWithin (fun q : ℂ => q * F_prod q) (Metric.ball 0 1) 0 :=
        derivWithin_congr eta15_cuspFunction_eqOn (eta15_cuspFunction_eqOn hmem)
    _ = 1 := by
        rw [derivWithin_fun_mul differentiableWithinAt_fun_id hF_diff,
          derivWithin_id' _ _ (Metric.isOpen_ball.uniqueDiffWithinAt hmem), hF0]
        ring

end Eta15Basics

section Eta15AtkinLehner

/-- Complex-plane Möbius action attached to `σ : SL(2, ℤ)`. -/
def mobiusC (σ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  ((σ.1 0 0 : ℂ) * w + (σ.1 0 1 : ℂ)) / ((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ))

lemma denom_mobiusC_eq (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    (σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ) = denom σ (⟨w, hw⟩ : ℍ) := by
  simp [denom]

lemma denom_mobiusC_ne_zero (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    (σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ) ≠ 0 := by
  rw [denom_mobiusC_eq σ hw]
  exact denom_ne_zero σ ⟨w, hw⟩

lemma coe_smul_SL_eq_mobiusC (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ((σ • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = mobiusC σ w := by
  have hdet : 0 < (mapGL ℝ σ).det.val := by
    have h1 : (mapGL ℝ σ).det.val = 1 := by
      simp [mapGL]
    rw [h1]; exact zero_lt_one
  change (((mapGL ℝ σ) • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = mobiusC σ w
  rw [coe_smul_of_det_pos hdet]
  simp [mobiusC, num, denom]

lemma mobiusC_mem_upperHalfPlaneSet (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    mobiusC σ w ∈ upperHalfPlaneSet := by
  rw [← coe_smul_SL_eq_mobiusC σ hw]
  exact (σ • (⟨w, hw⟩ : ℍ)).2

lemma hasDerivAt_mobiusC (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    HasDerivAt (mobiusC σ) ((((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) ^ 2)⁻¹) w := by
  have hnum : HasDerivAt (fun z : ℂ => (σ.1 0 0 : ℂ) * z + (σ.1 0 1 : ℂ)) (σ.1 0 0 : ℂ) w := by
    simpa using (hasDerivAt_id w |>.const_mul (σ.1 0 0 : ℂ) |>.add_const (σ.1 0 1 : ℂ))
  have hden : HasDerivAt (fun z : ℂ => (σ.1 1 0 : ℂ) * z + (σ.1 1 1 : ℂ)) (σ.1 1 0 : ℂ) w := by
    simpa using (hasDerivAt_id w |>.const_mul (σ.1 1 0 : ℂ) |>.add_const (σ.1 1 1 : ℂ))
  have hdiv := hnum.div hden (denom_mobiusC_ne_zero σ hw)
  have hdetC : (σ.1 0 0 : ℂ) * (σ.1 1 1 : ℂ) - (σ.1 0 1 : ℂ) * (σ.1 1 0 : ℂ) = 1 := by
    have hdetZ := σ.2
    rw [Matrix.det_fin_two] at hdetZ
    exact_mod_cast hdetZ
  refine hdiv.congr_deriv ?_
  have htop : (σ.1 0 0 : ℂ) * ((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) -
      ((σ.1 0 0 : ℂ) * w + (σ.1 0 1 : ℂ)) * (σ.1 1 0 : ℂ) = 1 := by
    linear_combination hdetC
  rw [htop, one_div]

/-- Logarithmic derivative transformation of Dedekind's `η` under any `σ ∈ SL(2, ℤ)` via `E₂`. -/
lemma logDeriv_eta_comp_mobiusC (σ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    logDeriv (ModularForm.eta ∘ mobiusC σ) w =
      logDeriv ModularForm.eta w +
        ((σ.1 1 0 : ℂ) / 2) / ((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) := by
  let τ : ℍ := ⟨w, hw⟩
  have hmob_mem := mobiusC_mem_upperHalfPlaneSet σ hw
  have hderiv := hasDerivAt_mobiusC σ hw
  rw [logDeriv_comp (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmob_mem)
    hderiv.differentiableAt, hderiv.deriv]
  have hmob_eq : (⟨mobiusC σ w, hmob_mem⟩ : ℍ) = σ • τ := by
    ext; exact (coe_smul_SL_eq_mobiusC σ hw).symm
  have heta_mob : logDeriv ModularForm.eta (mobiusC σ w) =
      (↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (σ • τ) := by
    rw [← hmob_eq]
    exact ModularForm.logDeriv_eta_eq_E2 ⟨mobiusC σ w, hmob_mem⟩
  have heta_w : logDeriv ModularForm.eta w =
      (↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 τ :=
    ModularForm.logDeriv_eta_eq_E2 τ
  have hE2 := congr($(EisensteinSeries.E2_slash_action σ) τ)
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EisensteinSeries.D2, riemannZeta_two] at hE2
  have hden_eq : denom σ τ = (σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ) := by simp [denom, τ]
  have hden_ne : (σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ) ≠ 0 := denom_mobiusC_ne_zero σ hw
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzpow2 : ((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) ^ (-2 : ℤ) =
      (((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) ^ 2)⁻¹ := by
    rw [_root_.zpow_neg]
    rfl
  rw [hden_eq, hzpow2] at hE2
  rw [heta_mob, heta_w]
  have hmul : (↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (σ • τ) *
      (((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) ^ 2)⁻¹ =
      (↑Real.pi * Complex.I / 12) * (EisensteinSeries.E2 (σ • τ) *
        (((σ.1 1 0 : ℂ) * w + (σ.1 1 1 : ℂ)) ^ 2)⁻¹) := by ring
  rw [hmul, hE2]
  field_simp [hden_ne, hpi_ne]
  linear_combination -12 * (σ.1 1 0 : ℂ) * Complex.I_sq

lemma logDeriv_eta_comp_mobiusC_mul (σ : SL(2, ℤ)) (m : ℕ) (hm : 0 < m)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    logDeriv (fun z' : ℂ => ModularForm.eta (mobiusC σ ((m : ℂ) * z'))) z =
      logDeriv (fun z' : ℂ => ModularForm.eta ((m : ℂ) * z')) z +
        ((m : ℂ) * (σ.1 1 0 : ℂ) / 2) / ((σ.1 1 0 : ℂ) * ((m : ℂ) * z) + (σ.1 1 1 : ℂ)) := by
  have hm_mem := mul_nat_mem_upperHalfPlaneSet hm hz
  have hlin : HasDerivAt (fun z' : ℂ => (m : ℂ) * z') (m : ℂ) z := by
    simpa using (hasDerivAt_id z |>.const_mul (m : ℂ))
  have hcomp1 : (fun z' : ℂ => ModularForm.eta (mobiusC σ ((m : ℂ) * z'))) =
      (ModularForm.eta ∘ mobiusC σ) ∘ (fun z' : ℂ => (m : ℂ) * z') := rfl
  have hcomp2 : (fun z' : ℂ => ModularForm.eta ((m : ℂ) * z')) =
      ModularForm.eta ∘ (fun z' : ℂ => (m : ℂ) * z') := rfl
  have hdiff_mob : DifferentiableAt ℂ (ModularForm.eta ∘ mobiusC σ) ((m : ℂ) * z) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (mobiusC_mem_upperHalfPlaneSet σ hm_mem)).comp ((m : ℂ) * z)
      (hasDerivAt_mobiusC σ hm_mem).differentiableAt
  rw [hcomp1, logDeriv_comp hdiff_mob hlin.differentiableAt, hlin.deriv,
    logDeriv_eta_comp_mobiusC σ hm_mem,
    hcomp2, logDeriv_comp (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm_mem)
      hlin.differentiableAt, hlin.deriv]
  ring

/-- Complex-plane weight-`2` slash expression for `eta15C` by `g : GL (Fin 2) ℝ` (`det g = 1`). -/
def slashEta15C (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := g
  eta15C (((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ))) *
    (((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) ^ 2)⁻¹

lemma eta15_slash_apply_eq_slashEta15C {g : GL (Fin 2) ℝ} (hdet1 : g.det.val = 1) (τ : ℍ) :
    (eta15 ∣[(2 : ℤ)] g) τ = slashEta15C g (τ : ℂ) := by
  have hdet_pos : 0 < g.det.val := by rw [hdet1]; exact zero_lt_one
  rw [slash_apply_of_det_eq_one hdet1]
  change eta15C ((g • τ : ℍ) : ℂ) * denom g τ ^ (-2 : ℤ) = slashEta15C g (τ : ℂ)
  rw [coe_smul_of_det_pos hdet_pos]
  dsimp [slashEta15C, num, denom]
  rw [_root_.zpow_neg]
  rfl

/-- Any `d = 15` Atkin–Lehner matrix `mkAtkinLehnerGL 15 15 _ α β γ δ hdet` scales `eta15` by a
non-zero constant under the weight-`2` slash action. -/
lemma exists_const_eta15_slash_coset15 (α β γ δ : ℤ)
    (hdet : (15 : ℤ) * α * δ - ((15 / 15 : ℕ) : ℤ) * β * γ = 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      eta15 ∣[(2 : ℤ)] mkAtkinLehnerGL 15 15 (by decide) α β γ δ hdet = c • eta15 := by
  let g := mkAtkinLehnerGL 15 15 (by decide) α β γ δ hdet
  have hdet' : (15 : ℤ) * α * δ - β * γ = 1 := by simpa using hdet
  let σ₁ : SL(2, ℤ) := ⟨!![α, β; γ, 15 * δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₃ : SL(2, ℤ) := ⟨!![3 * α, β; γ, 5 * δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₅ : SL(2, ℤ) := ⟨!![5 * α, β; γ, 3 * δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₁₅ : SL(2, ℤ) := ⟨!![15 * α, β; γ, δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let F_lhs : ℂ → ℂ := fun z =>
    (ModularForm.eta (mobiusC σ₁ (((15 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₃ (((5 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₅ (((3 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₁₅ (((1 : ℕ) : ℂ) * z))) *
    ((15 : ℂ)⁻¹ * (((γ : ℂ) * z + (δ : ℂ)) ^ 2)⁻¹)
  have hs15_pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hs15C_ne : (Real.sqrt (15 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs15_pos.ne'
  have hs15C_sq : (Real.sqrt (15 : ℝ) : ℂ) ^ 2 = (15 : ℂ) := by
    have hR : (Real.sqrt (15 : ℝ)) ^ 2 = (15 : ℝ) := Real.sq_sqrt (by norm_num)
    exact_mod_cast hR
  have hslash_eq_F : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet → slashEta15C g z = F_lhs z := by
    intro z hz
    have hden_z_ne : (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₁₅] using denom_mobiusC_ne_zero σ₁₅ hz
    have hg_den : ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * z +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
        (Real.sqrt (15 : ℝ) : ℂ) * ((γ : ℂ) * z + (δ : ℂ)) := by
      rw [show g = mkAtkinLehnerGL 15 15 (by decide) α β γ δ hdet from rfl,
        mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      push_cast; norm_num; ring
    have hg_arg : (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * z +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * z +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) =
        ((15 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((15 : ℂ) * ((γ : ℂ) * z + (δ : ℂ))) := by
      rw [hg_den, show g = mkAtkinLehnerGL 15 15 (by decide) α β γ δ hdet from rfl,
        mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      push_cast
      field_simp [hs15C_ne, hden_z_ne]
      rw [hs15C_sq]; ring
    have hm1 : ((15 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((15 : ℂ) * ((γ : ℂ) * z + (δ : ℂ))) =
        mobiusC σ₁ (((15 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₁]; push_cast; field_simp [hden_z_ne]
    have hm3 : 3 * (((15 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((15 : ℂ) * ((γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₃ (((5 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₃]; push_cast; field_simp [hden_z_ne]; ring
    have hm5 : 5 * (((15 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((15 : ℂ) * ((γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₅ (((3 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₅]; push_cast; field_simp [hden_z_ne]; ring
    have hm15 : 15 * (((15 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((15 : ℂ) * ((γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₁₅ (((1 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₁₅]; push_cast; field_simp [hden_z_ne]
    dsimp [slashEta15C, eta15C, F_lhs]
    rw [hg_arg, hm3, hm5, hm15, hm1, hg_den, mul_pow, hs15C_sq, mul_inv]
    norm_num
  have hlogDeriv : ∀ z ∈ upperHalfPlaneSet, logDeriv F_lhs z = logDeriv eta15C z := by
    intro z hz
    have hden_z_ne : (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₁₅] using denom_mobiusC_ne_zero σ₁₅ hz
    let f1 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₁ (((15 : ℕ) : ℂ) * w))
    let f3 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₃ (((5 : ℕ) : ℂ) * w))
    let f5 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₅ (((3 : ℕ) : ℂ) * w))
    let f15 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₁₅ (((1 : ℕ) : ℂ) * w))
    let fd : ℂ → ℂ := fun w => (15 : ℂ)⁻¹ * (((γ : ℂ) * w + (δ : ℂ)) ^ 2)⁻¹
    have hdf : ∀ (σ : SL(2, ℤ)) (m : ℕ), 0 < m →
        DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ ((m : ℂ) * w))) z ∧
        ModularForm.eta (mobiusC σ ((m : ℂ) * z)) ≠ 0 := by
      intro σ m hm
      have hm_z := mul_nat_mem_upperHalfPlaneSet hm hz
      refine ⟨((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ hm_z)).comp ((m : ℂ) * z)
        (hasDerivAt_mobiusC σ hm_z).differentiableAt).comp z
        (differentiableAt_id.const_mul (m : ℂ)),
        ModularForm.eta_ne_zero (mobiusC_mem_upperHalfPlaneSet σ hm_z)⟩
    obtain ⟨hd1, hn1⟩ := hdf σ₁ 15 (by decide)
    obtain ⟨hd3, hn3⟩ := hdf σ₃ 5 (by decide)
    obtain ⟨hd5, hn5⟩ := hdf σ₅ 3 (by decide)
    obtain ⟨hd15, hn15⟩ := hdf σ₁₅ 1 (by decide)
    have hdd_lin : HasDerivAt (fun w : ℂ => (γ : ℂ) * w + (δ : ℂ)) (γ : ℂ) z := by
      simpa using (hasDerivAt_id z |>.const_mul (γ : ℂ) |>.add_const (δ : ℂ))
    have hdd_base : HasDerivAt (fun w : ℂ => ((γ : ℂ) * w + (δ : ℂ)) ^ 2)
        (2 * ((γ : ℂ) * z + (δ : ℂ)) * (γ : ℂ)) z := by
      simpa using (hdd_lin.fun_pow 2)
    have hdd : HasDerivAt fd
        ((15 : ℂ)⁻¹ * (-(2 * ((γ : ℂ) * z + (δ : ℂ)) * (γ : ℂ)) /
          (((γ : ℂ) * z + (δ : ℂ)) ^ 2) ^ 2)) z :=
      (hdd_base.fun_inv (pow_ne_zero 2 hden_z_ne)).const_mul (15 : ℂ)⁻¹
    have hnd : fd z ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 hden_z_ne))
    have hn13 : (f1 * f3) z ≠ 0 := mul_ne_zero hn1 hn3
    have hn135 : ((f1 * f3) * f5) z ≠ 0 := mul_ne_zero hn13 hn5
    have hn13515 : (((f1 * f3) * f5) * f15) z ≠ 0 := mul_ne_zero hn135 hn15
    have hFlhs_eq : F_lhs = (((f1 * f3) * f5) * f15) * fd := rfl
    rw [hFlhs_eq,
      logDeriv_mul (f := ((f1 * f3) * f5) * f15) (g := fd) z hn13515 hnd
        (((hd1.mul hd3).mul hd5).mul hd15) hdd.differentiableAt,
      logDeriv_mul (f := (f1 * f3) * f5) (g := f15) z hn135 hn15
        ((hd1.mul hd3).mul hd5) hd15,
      logDeriv_mul (f := f1 * f3) (g := f5) z hn13 hn5 (hd1.mul hd3) hd5,
      logDeriv_mul (f := f1) (g := f3) z hn1 hn3 hd1 hd3]
    rw [logDeriv_eta_comp_mobiusC_mul σ₁ 15 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₃ 5 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₅ 3 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₁₅ 1 (by decide) hz]
    have hlog_fd : logDeriv fd z = -(2 * (γ : ℂ)) / ((γ : ℂ) * z + (δ : ℂ)) := by
      rw [logDeriv_apply, hdd.deriv]
      dsimp [fd]
      field_simp [hden_z_ne]
    rw [hlog_fd]
    -- Expand `logDeriv eta15C z` into its 4 factors
    let e1 : ℂ → ℂ := ModularForm.eta
    let e3 : ℂ → ℂ := fun w => ModularForm.eta (((3 : ℕ) : ℂ) * w)
    let e5 : ℂ → ℂ := fun w => ModularForm.eta (((5 : ℕ) : ℂ) * w)
    let e15 : ℂ → ℂ := fun w => ModularForm.eta (((15 : ℕ) : ℂ) * w)
    have he1_d := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have he3_d := differentiableAt_eta_mul_const 3 (by decide) hz
    have he5_d := differentiableAt_eta_mul_const 5 (by decide) hz
    have he15_d := differentiableAt_eta_mul_const 15 (by decide) hz
    have he1_n : e1 z ≠ 0 := ModularForm.eta_ne_zero hz
    have he3_n : e3 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 3) hz)
    have he5_n : e5 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 5) hz)
    have he15_n : e15 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 15) hz)
    have he13_n : (e1 * e3) z ≠ 0 := mul_ne_zero he1_n he3_n
    have he135_n : ((e1 * e3) * e5) z ≠ 0 := mul_ne_zero he13_n he5_n
    have heta15C_eq : eta15C = ((e1 * e3) * e5) * e15 := by
      ext w; simp [eta15C, e1, e3, e5, e15]
    rw [heta15C_eq,
      logDeriv_mul (f := (e1 * e3) * e5) (g := e15) z he135_n he15_n
        ((he1_d.mul he3_d).mul he5_d) he15_d,
      logDeriv_mul (f := e1 * e3) (g := e5) z he13_n he5_n (he1_d.mul he3_d) he5_d,
      logDeriv_mul (f := e1) (g := e3) z he1_n he3_n he1_d he3_d]
    have he1_eq : (fun z' : ℂ => ModularForm.eta (((1 : ℕ) : ℂ) * z')) = e1 := by
      ext w; simp [e1]
    rw [he1_eq]
    change logDeriv e15 z + _ + (logDeriv e5 z + _) + (logDeriv e3 z + _) + (logDeriv e1 z + _) +
        -(2 * (γ : ℂ)) / ((γ : ℂ) * z + (δ : ℂ)) =
      logDeriv e1 z + logDeriv e3 z + logDeriv e5 z + logDeriv e15 z
    dsimp [σ₁, σ₃, σ₅, σ₁₅]
    push_cast
    field_simp [hden_z_ne]
    ring
  have hF_diff : DifferentiableOn ℂ F_lhs upperHalfPlaneSet := by
    intro z hz
    have hm1 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 15) hz
    have hm3 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 5) hz
    have hm5 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 3) hz
    have hm15 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 1) hz
    have hd1 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₁ (((15 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₁ hm1)).comp _
        (hasDerivAt_mobiusC σ₁ hm1).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd3 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₃ (((5 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₃ hm3)).comp _
        (hasDerivAt_mobiusC σ₃ hm3).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd5 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₅ (((3 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₅ hm5)).comp _
        (hasDerivAt_mobiusC σ₅ hm5).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd15 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₁₅ (((1 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₁₅ hm15)).comp _
        (hasDerivAt_mobiusC σ₁₅ hm15).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hden_z_ne : (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₁₅] using denom_mobiusC_ne_zero σ₁₅ hz
    have hdd : DifferentiableAt ℂ (fun w : ℂ => (15 : ℂ)⁻¹ * (((γ : ℂ) * w + (δ : ℂ)) ^ 2)⁻¹) z :=
      (differentiableAt_const _).fun_mul
        ((((differentiableAt_id.const_mul (γ : ℂ) |>.add_const (δ : ℂ)).fun_pow 2)).fun_inv
          (pow_ne_zero 2 hden_z_ne))
    exact ((((hd1.fun_mul hd3).fun_mul hd5).fun_mul hd15).fun_mul hdd).differentiableWithinAt
  have hF_ne : ∀ z ∈ upperHalfPlaneSet, F_lhs z ≠ 0 := by
    intro z hz
    rw [← hslash_eq_F hz, ← eta15_slash_apply_eq_slashEta15C
      (mkAtkinLehnerGL_det 15 15 (by decide) α β γ δ hdet) ⟨z, hz⟩,
      slash_apply_of_det_eq_one (mkAtkinLehnerGL_det 15 15 (by decide) α β γ δ hdet)]
    exact mul_ne_zero (eta15_ne_zero _) (zpow_ne_zero _ (denom_ne_zero g ⟨z, hz⟩))
  obtain ⟨c, hc_ne, heqOn⟩ :
      ∃ c : ℂ, c ≠ 0 ∧ upperHalfPlaneSet.EqOn F_lhs (c • eta15C) := by
    rw [← logDeriv_eqOn_iff hF_diff
      (fun z hz => (differentiableAt_eta15C hz).differentiableWithinAt)
      isOpen_upperHalfPlaneSet (Convex.isPreconnected (convex_halfSpace_im_gt 0))
      (fun z hz => eta15C_ne_zero hz) hF_ne]
    exact hlogDeriv
  refine ⟨c, hc_ne, ?_⟩
  ext τ
  rw [eta15_slash_apply_eq_slashEta15C (mkAtkinLehnerGL_det 15 15 (by decide) α β γ δ hdet) τ,
    hslash_eq_F τ.2, heqOn τ.2]
  rfl

/-- Any `d = 5` Atkin–Lehner matrix `mkAtkinLehnerGL 15 5 _ α β γ δ hdet` scales `eta15` by a
non-zero constant under the weight-`2` slash action. -/
lemma exists_const_eta15_slash_coset5 (α β γ δ : ℤ)
    (hdet : (5 : ℤ) * α * δ - ((15 / 5 : ℕ) : ℤ) * β * γ = 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      eta15 ∣[(2 : ℤ)] mkAtkinLehnerGL 15 5 (by decide) α β γ δ hdet = c • eta15 := by
  let g := mkAtkinLehnerGL 15 5 (by decide) α β γ δ hdet
  have hdet' : (5 : ℤ) * α * δ - 3 * β * γ = 1 := by simpa using hdet
  let σ₁ : SL(2, ℤ) := ⟨!![α, β; 3 * γ, 5 * δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₃ : SL(2, ℤ) := ⟨!![α, 3 * β; γ, 5 * δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₅ : SL(2, ℤ) := ⟨!![5 * α, β; 3 * γ, δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let σ₁₅ : SL(2, ℤ) := ⟨!![5 * α, 3 * β; γ, δ], by rw [Matrix.det_fin_two]; dsimp; linarith⟩
  let F_lhs : ℂ → ℂ := fun z =>
    (ModularForm.eta (mobiusC σ₁ (((5 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₃ (((15 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₅ (((1 : ℕ) : ℂ) * z)) *
     ModularForm.eta (mobiusC σ₁₅ (((3 : ℕ) : ℂ) * z))) *
    ((5 : ℂ)⁻¹ * ((3 * (γ : ℂ) * z + (δ : ℂ)) ^ 2)⁻¹)
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5C_ne : (Real.sqrt (5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs5_pos.ne'
  have hs5C_sq : (Real.sqrt (5 : ℝ) : ℂ) ^ 2 = (5 : ℂ) := by
    have hR : (Real.sqrt (5 : ℝ)) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    exact_mod_cast hR
  have hslash_eq_F : ∀ {z : ℂ}, z ∈ upperHalfPlaneSet → slashEta15C g z = F_lhs z := by
    intro z hz
    have hden_z_ne : 3 * (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₅] using denom_mobiusC_ne_zero σ₅ hz
    have hg_den : ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * z +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
        (Real.sqrt (5 : ℝ) : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ)) := by
      rw [show g = mkAtkinLehnerGL 15 5 (by decide) α β γ δ hdet from rfl,
        mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
      push_cast; ring
    have hg_arg : (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * z +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * z +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) =
        ((5 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((5 : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ))) := by
      rw [hg_den, show g = mkAtkinLehnerGL 15 5 (by decide) α β γ δ hdet from rfl,
        mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01]
      push_cast
      field_simp [hs5C_ne, hden_z_ne]
      rw [hs5C_sq]; ring
    have hm1 : ((5 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((5 : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ))) =
        mobiusC σ₁ (((5 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₁]; push_cast; field_simp [hden_z_ne]
    have hm3 : 3 * (((5 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((5 : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₃ (((15 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₃]; push_cast
      rw [show (γ : ℂ) * (15 * z) + 5 * (δ : ℂ) = 5 * (3 * (γ : ℂ) * z + (δ : ℂ)) by ring]
      field_simp [hden_z_ne]; ring
    have hm5 : 5 * (((5 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((5 : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₅ (((1 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₅]; push_cast; field_simp [hden_z_ne]
    have hm15 : 15 * (((5 : ℂ) * (α : ℂ) * z + (β : ℂ)) / ((5 : ℂ) * (3 * (γ : ℂ) * z + (δ : ℂ)))) =
        mobiusC σ₁₅ (((3 : ℕ) : ℂ) * z) := by
      dsimp [mobiusC, σ₁₅]; push_cast
      field_simp [hden_z_ne]; ring
    dsimp [slashEta15C, eta15C, F_lhs]
    rw [hg_arg, hm3, hm5, hm15, hm1, hg_den, mul_pow, hs5C_sq, mul_inv]
    norm_num
  have hlogDeriv : ∀ z ∈ upperHalfPlaneSet, logDeriv F_lhs z = logDeriv eta15C z := by
    intro z hz
    have hden_z_ne : 3 * (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₅] using denom_mobiusC_ne_zero σ₅ hz
    let f1 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₁ (((5 : ℕ) : ℂ) * w))
    let f3 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₃ (((15 : ℕ) : ℂ) * w))
    let f5 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₅ (((1 : ℕ) : ℂ) * w))
    let f15 : ℂ → ℂ := fun w => ModularForm.eta (mobiusC σ₁₅ (((3 : ℕ) : ℂ) * w))
    let fd : ℂ → ℂ := fun w => (5 : ℂ)⁻¹ * ((3 * (γ : ℂ) * w + (δ : ℂ)) ^ 2)⁻¹
    have hdf : ∀ (σ : SL(2, ℤ)) (m : ℕ), 0 < m →
        DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ ((m : ℂ) * w))) z ∧
        ModularForm.eta (mobiusC σ ((m : ℂ) * z)) ≠ 0 := by
      intro σ m hm
      have hm_z := mul_nat_mem_upperHalfPlaneSet hm hz
      refine ⟨((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ hm_z)).comp ((m : ℂ) * z)
        (hasDerivAt_mobiusC σ hm_z).differentiableAt).comp z
        (differentiableAt_id.const_mul (m : ℂ)),
        ModularForm.eta_ne_zero (mobiusC_mem_upperHalfPlaneSet σ hm_z)⟩
    obtain ⟨hd1, hn1⟩ := hdf σ₁ 5 (by decide)
    obtain ⟨hd3, hn3⟩ := hdf σ₃ 15 (by decide)
    obtain ⟨hd5, hn5⟩ := hdf σ₅ 1 (by decide)
    obtain ⟨hd15, hn15⟩ := hdf σ₁₅ 3 (by decide)
    have hdd_lin : HasDerivAt (fun w : ℂ => 3 * (γ : ℂ) * w + (δ : ℂ)) (3 * (γ : ℂ)) z := by
      simpa [mul_assoc] using (hasDerivAt_id z |>.const_mul (3 * (γ : ℂ)) |>.add_const (δ : ℂ))
    have hdd_base : HasDerivAt (fun w : ℂ => (3 * (γ : ℂ) * w + (δ : ℂ)) ^ 2)
        (2 * (3 * (γ : ℂ) * z + (δ : ℂ)) * (3 * (γ : ℂ))) z := by
      simpa using (hdd_lin.fun_pow 2)
    have hdd : HasDerivAt fd
        ((5 : ℂ)⁻¹ * (-(2 * (3 * (γ : ℂ) * z + (δ : ℂ)) * (3 * (γ : ℂ))) /
          ((3 * (γ : ℂ) * z + (δ : ℂ)) ^ 2) ^ 2)) z :=
      (hdd_base.fun_inv (pow_ne_zero 2 hden_z_ne)).const_mul (5 : ℂ)⁻¹
    have hnd : fd z ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 hden_z_ne))
    have hn13 : (f1 * f3) z ≠ 0 := mul_ne_zero hn1 hn3
    have hn135 : ((f1 * f3) * f5) z ≠ 0 := mul_ne_zero hn13 hn5
    have hn13515 : (((f1 * f3) * f5) * f15) z ≠ 0 := mul_ne_zero hn135 hn15
    have hFlhs_eq : F_lhs = (((f1 * f3) * f5) * f15) * fd := rfl
    rw [hFlhs_eq,
      logDeriv_mul (f := ((f1 * f3) * f5) * f15) (g := fd) z hn13515 hnd
        (((hd1.mul hd3).mul hd5).mul hd15) hdd.differentiableAt,
      logDeriv_mul (f := (f1 * f3) * f5) (g := f15) z hn135 hn15
        ((hd1.mul hd3).mul hd5) hd15,
      logDeriv_mul (f := f1 * f3) (g := f5) z hn13 hn5 (hd1.mul hd3) hd5,
      logDeriv_mul (f := f1) (g := f3) z hn1 hn3 hd1 hd3]
    rw [logDeriv_eta_comp_mobiusC_mul σ₁ 5 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₃ 15 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₅ 1 (by decide) hz,
      logDeriv_eta_comp_mobiusC_mul σ₁₅ 3 (by decide) hz]
    have hlog_fd : logDeriv fd z = -(6 * (γ : ℂ)) / (3 * (γ : ℂ) * z + (δ : ℂ)) := by
      rw [logDeriv_apply, hdd.deriv]
      dsimp [fd]
      field_simp [hden_z_ne]
      ring
    rw [hlog_fd]
    let e1 : ℂ → ℂ := ModularForm.eta
    let e3 : ℂ → ℂ := fun w => ModularForm.eta (((3 : ℕ) : ℂ) * w)
    let e5 : ℂ → ℂ := fun w => ModularForm.eta (((5 : ℕ) : ℂ) * w)
    let e15 : ℂ → ℂ := fun w => ModularForm.eta (((15 : ℕ) : ℂ) * w)
    have he1_d := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have he3_d := differentiableAt_eta_mul_const 3 (by decide) hz
    have he5_d := differentiableAt_eta_mul_const 5 (by decide) hz
    have he15_d := differentiableAt_eta_mul_const 15 (by decide) hz
    have he1_n : e1 z ≠ 0 := ModularForm.eta_ne_zero hz
    have he3_n : e3 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 3) hz)
    have he5_n : e5 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 5) hz)
    have he15_n : e15 z ≠ 0 :=
      ModularForm.eta_ne_zero (mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 15) hz)
    have he13_n : (e1 * e3) z ≠ 0 := mul_ne_zero he1_n he3_n
    have he135_n : ((e1 * e3) * e5) z ≠ 0 := mul_ne_zero he13_n he5_n
    have heta15C_eq : eta15C = ((e1 * e3) * e5) * e15 := by
      ext w; simp [eta15C, e1, e3, e5, e15]
    rw [heta15C_eq,
      logDeriv_mul (f := (e1 * e3) * e5) (g := e15) z he135_n he15_n
        ((he1_d.mul he3_d).mul he5_d) he15_d,
      logDeriv_mul (f := e1 * e3) (g := e5) z he13_n he5_n (he1_d.mul he3_d) he5_d,
      logDeriv_mul (f := e1) (g := e3) z he1_n he3_n he1_d he3_d]
    have he1_eq : (fun z' : ℂ => ModularForm.eta (((1 : ℕ) : ℂ) * z')) = e1 := by
      ext w; simp [e1]
    rw [he1_eq]
    change logDeriv e5 z + _ + (logDeriv e15 z + _) + (logDeriv e1 z + _) + (logDeriv e3 z + _) +
        -(6 * (γ : ℂ)) / (3 * (γ : ℂ) * z + (δ : ℂ)) =
      logDeriv e1 z + logDeriv e3 z + logDeriv e5 z + logDeriv e15 z
    dsimp [σ₁, σ₃, σ₅, σ₁₅]
    push_cast
    rw [show (γ : ℂ) * (15 * z) + 5 * (δ : ℂ) = 5 * (3 * (γ : ℂ) * z + (δ : ℂ)) by ring,
      show (γ : ℂ) * (3 * z) + (δ : ℂ) = 3 * (γ : ℂ) * z + (δ : ℂ) by ring]
    field_simp [hden_z_ne]
    ring
  have hF_diff : DifferentiableOn ℂ F_lhs upperHalfPlaneSet := by
    intro z hz
    have hm1 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 5) hz
    have hm3 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 15) hz
    have hm5 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 1) hz
    have hm15 := mul_nat_mem_upperHalfPlaneSet (by decide : 0 < 3) hz
    have hd1 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₁ (((5 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₁ hm1)).comp _
        (hasDerivAt_mobiusC σ₁ hm1).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd3 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₃ (((15 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₃ hm3)).comp _
        (hasDerivAt_mobiusC σ₃ hm3).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd5 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₅ (((1 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₅ hm5)).comp _
        (hasDerivAt_mobiusC σ₅ hm5).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hd15 : DifferentiableAt ℂ (fun w => ModularForm.eta (mobiusC σ₁₅ (((3 : ℕ) : ℂ) * w))) z :=
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (mobiusC_mem_upperHalfPlaneSet σ₁₅ hm15)).comp _
        (hasDerivAt_mobiusC σ₁₅ hm15).differentiableAt).comp z (differentiableAt_id.const_mul _))
    have hden_z_ne : 3 * (γ : ℂ) * z + (δ : ℂ) ≠ 0 := by
      simpa [σ₅] using denom_mobiusC_ne_zero σ₅ hz
    have hdd : DifferentiableAt ℂ (fun w : ℂ => (5 : ℂ)⁻¹ * ((3 * (γ : ℂ) * w + (δ : ℂ)) ^ 2)⁻¹) z :=
      (differentiableAt_const _).fun_mul
        ((((differentiableAt_id.const_mul (3 * (γ : ℂ)) |>.add_const (δ : ℂ)).fun_pow 2)).fun_inv
          (pow_ne_zero 2 hden_z_ne))
    exact ((((hd1.fun_mul hd3).fun_mul hd5).fun_mul hd15).fun_mul hdd).differentiableWithinAt
  have hF_ne : ∀ z ∈ upperHalfPlaneSet, F_lhs z ≠ 0 := by
    intro z hz
    rw [← hslash_eq_F hz, ← eta15_slash_apply_eq_slashEta15C
      (mkAtkinLehnerGL_det 15 5 (by decide) α β γ δ hdet) ⟨z, hz⟩,
      slash_apply_of_det_eq_one (mkAtkinLehnerGL_det 15 5 (by decide) α β γ δ hdet)]
    exact mul_ne_zero (eta15_ne_zero _) (zpow_ne_zero _ (denom_ne_zero g ⟨z, hz⟩))
  obtain ⟨c, hc_ne, heqOn⟩ :
      ∃ c : ℂ, c ≠ 0 ∧ upperHalfPlaneSet.EqOn F_lhs (c • eta15C) := by
    rw [← logDeriv_eqOn_iff hF_diff
      (fun z hz => (differentiableAt_eta15C hz).differentiableWithinAt)
      isOpen_upperHalfPlaneSet (Convex.isPreconnected (convex_halfSpace_im_gt 0))
      (fun z hz => eta15C_ne_zero hz) hF_ne]
    exact hlogDeriv
  refine ⟨c, hc_ne, ?_⟩
  ext τ
  rw [eta15_slash_apply_eq_slashEta15C (mkAtkinLehnerGL_det 15 5 (by decide) α β γ δ hdet) τ,
    hslash_eq_F τ.2, heqOn τ.2]
  rfl

/-- Uniform fixed-point evaluation: for any `q ≥ 1` and `a₀ ∈ ℤ` satisfying
`q ∣ (-1 - (15 / gcd(15, q)) * a₀ * a₀)`, if `eta15 ∣[2] smallDenomElem 15 _ q hq a₀ a₀ = c • eta15`
then evaluating at the elliptic fixed point `z_* = a₀ / q + i / (q √N₁) ∈ ℍ` forces `c = -1`. -/
lemma sign_eq_neg_one_of_eta15_slash_diag_smallDenomElem
    {q : ℕ} (hq : 0 < q) (a₀ : ℤ) {c : ℂ}
    (hslash : eta15 ∣[(2 : ℤ)] smallDenomElem 15 (by decide) q hq a₀ a₀ = c • eta15) :
    c = -1 := by
  let N₁ : ℕ := 15 / Nat.gcd 15 q
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 15 q))
      (Nat.gcd_pos_of_pos_left q (by decide))
  let M : ℕ := N₁ * (q * q)
  have hM_pos : 0 < M := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM_pos)
  have hsM_ne : Real.sqrt (M : ℝ) ≠ 0 := hsM_pos.ne'
  have hsMC_ne : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsM_ne
  let τ₀ : ℍ := ⟨((Real.sqrt (M : ℝ))⁻¹ : ℝ) * Complex.I, by
    rw [Complex.mul_im]; simp; positivity⟩
  let τ_star : ℍ := transGL ((a₀ : ℝ) / (q : ℝ)) • τ₀
  have htrans_inv : transGL (-(a₀ : ℝ) / (q : ℝ)) • τ_star = τ₀ := by
    dsimp [τ_star]
    rw [← mul_smul]
    have hmul : transGL (-(a₀ : ℝ) / (q : ℝ)) * transGL ((a₀ : ℝ) / (q : ℝ)) = 1 := by
      rw [← transGL_add]
      have h0 : -(a₀ : ℝ) / (q : ℝ) + (a₀ : ℝ) / (q : ℝ) = 0 := by ring
      rw [h0, transGL_zero]
    rw [hmul, one_smul]
  have hfricke_fix : frickeGL M hM_pos • τ₀ = τ₀ := by
    ext
    have hdet : 0 < (frickeGL M hM_pos).det.val := by rw [frickeGL_det]; exact zero_lt_one
    rw [coe_smul_of_det_pos hdet]
    dsimp [num, denom, τ₀]
    push_cast
    field_simp [hsMC_ne, Complex.I_ne_zero]
    linear_combination -Complex.I_sq
  have hval : (eta15 ∣[(2 : ℤ)]
      (transGL ((a₀ : ℝ) / (q : ℝ)) * frickeGL M hM_pos * transGL (-(a₀ : ℝ) / (q : ℝ))))
      τ_star = c * eta15 τ_star := by
    simpa [smallDenomElem, N₁, M] using congr_fun hslash τ_star
  rw [SlashAction.slash_mul, SlashAction.slash_mul] at hval
  rw [slash_apply_of_det_eq_one (transGL_det _)] at hval
  have hden1 : denom (transGL (-(a₀ : ℝ) / (q : ℝ))) τ_star = 1 := by simp [denom, transGL]
  rw [hden1, _root_.one_zpow, mul_one, htrans_inv] at hval
  rw [slash_apply_of_det_eq_one (frickeGL_det M hM_pos)] at hval
  have hden_fricke : denom (frickeGL M hM_pos) τ₀ = Complex.I := by
    dsimp [denom, τ₀]
    push_cast
    simp only [add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hsMC_ne, one_mul]
  rw [hden_fricke, hfricke_fix] at hval
  rw [slash_apply_of_det_eq_one (transGL_det _)] at hval
  have hden2 : denom (transGL ((a₀ : ℝ) / (q : ℝ))) τ₀ = 1 := by simp [denom, transGL]
  rw [hden2, _root_.one_zpow, mul_one] at hval
  have hI_zpow : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by
    rw [_root_.zpow_neg]
    change (Complex.I ^ (2 : ℕ))⁻¹ = -1
    rw [Complex.I_sq]; norm_num
  rw [hI_zpow] at hval
  -- `hval : eta15 τ_star * (-1) = c * eta15 τ_star`
  exact mul_right_cancel₀ (eta15_ne_zero τ_star) (by linear_combination -hval)

/-- Prime Atkin–Lehner signs for `eta15`: `η₁₅(3) = +1`, `η₁₅(5) = -1`
    (hence `extendSign η₁₅ 15 = -1`, proved in `extendSign_η₁₅_15` below). -/
def η₁₅ (p : ℕ) : ℂ := if p = 5 then -1 else 1

lemma η₁₅_signs (p : ℕ) (_hp : p.Prime) (_hp15 : p ∣ 15) : η₁₅ p = 1 ∨ η₁₅ p = -1 := by
  dsimp [η₁₅]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma squarefree_15 : Squarefree (15 : ℕ) := by
  have hp3 : Squarefree (3 : ℕ) :=
    (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible.squarefree
  have hp5 : Squarefree (5 : ℕ) :=
    (Nat.prime_iff.mp (by decide : Nat.Prime 5)).irreducible.squarefree
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, hp3, hp5⟩

lemma extendSign_η₁₅_15 : extendSign η₁₅ 15 = -1 := by
  have h15 : (15 : ℕ) = 3 * 5 := rfl
  rw [h15, extendSign_coprime_mul η₁₅ (by decide : Nat.Coprime 3 5),
    extendSign_prime (by decide : Nat.Prime 3),
    extendSign_prime (by decide : Nat.Prime 5)]
  dsimp [η₁₅]; norm_num

lemma extendSign_η₁₅_5 : extendSign η₁₅ 5 = -1 := by
  rw [extendSign_prime (by decide : Nat.Prime 5)]
  dsimp [η₁₅]

lemma eta15_slash_diag_smallDenomElem {q : ℕ} (hq1 : 1 ≤ q) (hq3 : q ≤ 3)
    (a₀ : ℤ) (hcong : (q : ℤ) ∣ (-1 - ((15 / Nat.gcd 15 q : ℕ) : ℤ) * a₀ * a₀)) :
    eta15 ∣[(2 : ℤ)] smallDenomElem 15 (by decide) q hq1 a₀ a₀ = (-1 : ℂ) • eta15 := by
  have hcoset := smallDenomElem_mem_coset 15 (by decide) q hq1 a₀ a₀ hcong
  have hN₁_cases : 15 / Nat.gcd 15 q = 15 ∨ 15 / Nat.gcd 15 q = 5 := by
    interval_cases q <;> decide
  rcases hN₁_cases with h15 | h5
  · rw [h15] at hcoset
    rcases hcoset with ⟨_, _, α, β, γ, δ, hdet, hgeq⟩
    obtain ⟨c, _, hc_eq⟩ := exists_const_eta15_slash_coset15 α β γ δ hdet
    rw [← hgeq] at hc_eq
    have hc := sign_eq_neg_one_of_eta15_slash_diag_smallDenomElem hq1 a₀ hc_eq
    rwa [hc] at hc_eq
  · rw [h5] at hcoset
    rcases hcoset with ⟨_, _, α, β, γ, δ, hdet, hgeq⟩
    obtain ⟨c, _, hc_eq⟩ := exists_const_eta15_slash_coset5 α β γ δ hdet
    rw [← hgeq] at hc_eq
    have hc := sign_eq_neg_one_of_eta15_slash_diag_smallDenomElem hq1 a₀ hc_eq
    rwa [hc] at hc_eq

/-- Full equivariance of `eta15` under `atkinLehnerGroup 15` via `atkinLehnerSignHom`. -/
theorem eta15_slash_atkinLehnerGroup :
    ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup 15 (by decide)),
      eta15 ∣[(2 : ℤ)] g =
        ((atkinLehnerSignHom 15 (by decide) squarefree_15 η₁₅ η₁₅_signs ⟨g, hg⟩ : ℂˣ) : ℂ) •
          eta15 := by
  set ρ := atkinLehnerSignHom 15 (by decide) squarefree_15 η₁₅ η₁₅_signs
  let H : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {g : GL (Fin 2) ℝ | ∃ hg : g ∈ atkinLehnerGroup 15 (by decide),
        eta15 ∣[(2 : ℤ)] g = ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • eta15}
      one_mem' := by
        refine ⟨Subgroup.one_mem _, ?_⟩
        rw [SlashAction.slash_one]
        have h1 : (⟨1, Subgroup.one_mem _⟩ : atkinLehnerGroup 15 (by decide)) = 1 := rfl
        rw [h1, map_one, Units.val_one, one_smul]
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, h₁⟩ ⟨hg₂, h₂⟩
        refine ⟨Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
        have hdet₂ : 0 < g₂.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg₂]; exact zero_lt_one
        rw [SlashAction.slash_mul, h₁, smul_slash_of_det_pos hdet₂, h₂, smul_smul]
        have hmul : (⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂⟩ : atkinLehnerGroup 15 (by decide)) =
            ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
        rw [hmul, map_mul, Units.val_mul]
      inv_mem' := by
        rintro g ⟨hg, h⟩
        have hg_inv : g⁻¹ ∈ atkinLehnerGroup 15 (by decide) := Subgroup.inv_mem _ hg
        refine ⟨hg_inv, ?_⟩
        have hdet_inv : 0 < g⁻¹.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg_inv]; exact zero_lt_one
        have hstep := congr_arg (fun f : ℍ → ℂ => f ∣[(2 : ℤ)] g⁻¹) h
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
          smul_slash_of_det_pos hdet_inv] at hstep
        have h_inv_elem : (⟨g⁻¹, hg_inv⟩ : atkinLehnerGroup 15 (by decide)) = (⟨g, hg⟩)⁻¹ := rfl
        have hcancel : ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) = 1 := by
          rw [h_inv_elem, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        calc eta15 ∣[(2 : ℤ)] g⁻¹
          _ = (1 : ℂ) • (eta15 ∣[(2 : ℤ)] g⁻¹) := (one_smul ℂ _).symm
          _ = (((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ)) •
                (eta15 ∣[(2 : ℤ)] g⁻¹) := by rw [hcancel]
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) •
                (((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • (eta15 ∣[(2 : ℤ)] g⁻¹)) := (smul_smul _ _ _).symm
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) • eta15 := by rw [← hstep] }
  have hG0_neg1 : (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 15).map (mapGL ℝ) := by
    refine ⟨(-1 : SL(2, ℤ)), ?_, ?_⟩
    · show (-1 : SL(2, ℤ)) ∈ Gamma0 15; rw [Gamma0_mem]; simp
    · apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hG0_T1 : transGL 1 ∈ (Gamma0 15).map (mapGL ℝ) := by
    refine ⟨ModularGroup.T, ?_, ?_⟩
    · show ModularGroup.T ∈ Gamma0 15; rw [Gamma0_mem]; simp [ModularGroup.T]
    · apply Units.ext; ext i j
      have hmap : ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
          (ModularGroup.T.1 i j : ℝ) := rfl
      rw [hmap]
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, transGL]
  have hH_eq : H = atkinLehnerGroup 15 (by decide) := by
    refine atkinLehnerGroup_eq_of_small_denominators 15 (by decide) squarefree_15
      (fun g hgH => hgH.1) ?_ ?_ ?_
    · have h_al := gamma0_le_atkinLehnerGroup 15 (by decide) hG0_neg1
      refine ⟨h_al, ?_⟩
      rw [eta15_slash_neg_one]
      have hcd : cosetDivisor ⟨-1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff 15 _).mpr hG0_neg1)
      have hρ : ((ρ ⟨-1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₁₅ (cosetDivisor ⟨-1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · have h_al := gamma0_le_atkinLehnerGroup 15 (by decide) hG0_T1
      refine ⟨h_al, ?_⟩
      have hT : eta15 ∣[(2 : ℤ)] transGL 1 = eta15 := by simpa using eta15_slash_transGL_int 1
      rw [hT]
      have hcd : cosetDivisor ⟨transGL 1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff 15 _).mpr hG0_T1)
      have hρ : ((ρ ⟨transGL 1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₁₅ (cosetDivisor ⟨transGL 1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · intro q hq1 hqQ a b _ha _hb hcong
      have hq3 : q ≤ 3 := by
        have hqq : q * q ≤ 15 := Nat.le_sqrt.mp hqQ
        nlinarith
      set N₁ : ℕ := 15 / Nat.gcd 15 q
      have hN₁_dvd : N₁ ∣ 15 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 15 q)
      have hcoset := smallDenomElem_mem_coset 15 (by decide) q hq1 a b hcong
      have h_al : smallDenomElem 15 (by decide) q hq1 a b ∈ atkinLehnerGroup 15 (by decide) :=
        mem_atkinLehnerGroup_iff.mpr ⟨N₁, hN₁_dvd, hcoset⟩
      refine ⟨h_al, ?_⟩
      have hcd : cosetDivisor ⟨smallDenomElem 15 (by decide) q hq1 a b, h_al⟩ = N₁ :=
        cosetDivisor_eq_of_mem _ hcoset
      have hρ : ((ρ ⟨smallDenomElem 15 (by decide) q hq1 a b, h_al⟩ : ℂˣ) : ℂ) = -1 := by
        change extendSign η₁₅ (cosetDivisor ⟨smallDenomElem 15 (by decide) q hq1 a b, h_al⟩) = -1
        rw [hcd]
        have hN₁_cases : N₁ = 15 ∨ N₁ = 5 := by
          dsimp [N₁]; interval_cases q <;> decide
        rcases hN₁_cases with h15 | h5
        · rw [h15, extendSign_η₁₅_15]
        · rw [h5, extendSign_η₁₅_5]
      rw [hρ]
      -- For `q ∈ {1, 2, 3}` at `N = 15`, `hcong` forces `a ≡ b (mod q)`!
      let a₀ : ℤ := a % (q : ℤ)
      have ha_split : a = a₀ + (q : ℤ) * (a / (q : ℤ)) := by
        dsimp [a₀]; exact (Int.emod_add_mul_ediv a (q : ℤ)).symm
      have hab_mod : (q : ℤ) ∣ (b - a₀) := by
        dsimp [a₀]
        dsimp [N₁] at hcong
        interval_cases q
        · simp
        · have hgcd2 : Nat.gcd 15 2 = 1 := by decide
          rw [hgcd2] at hcong; norm_num at hcong
          have ha_eq : a = a % 2 + 2 * (a / 2) := (Int.emod_add_mul_ediv a 2).symm
          have hb_eq : b = b % 2 + 2 * (b / 2) := (Int.emod_add_mul_ediv b 2).symm
          have hrem : (2 : ℤ) ∣ (-1 - 15 * (a % 2) * (b % 2)) := by
            rcases hcong with ⟨k, hk⟩
            refine ⟨k + 15 * ((a % 2) * (b / 2) + (a / 2) * (b % 2) + 2 * (a / 2) * (b / 2)), ?_⟩
            have hk' : -1 - 15 * (a % 2 + 2 * (a / 2)) * (b % 2 + 2 * (b / 2)) = 2 * k := by
              rw [← ha_eq, ← hb_eq]; exact hk
            linear_combination hk'
          have ha_cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb_cases : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha_cases with haC | haC <;> rcases hb_cases with hbC | hbC <;>
            · rw [haC, hbC] at hrem; omega
        · have hgcd3 : Nat.gcd 15 3 = 3 := by decide
          rw [hgcd3] at hcong; norm_num at hcong
          have ha_eq : a = a % 3 + 3 * (a / 3) := (Int.emod_add_mul_ediv a 3).symm
          have hb_eq : b = b % 3 + 3 * (b / 3) := (Int.emod_add_mul_ediv b 3).symm
          have hrem : (3 : ℤ) ∣ (-1 - 5 * (a % 3) * (b % 3)) := by
            rcases hcong with ⟨k, hk⟩
            refine ⟨k + 5 * ((a % 3) * (b / 3) + (a / 3) * (b % 3) + 3 * (a / 3) * (b / 3)), ?_⟩
            have hk' : -1 - 5 * (a % 3 + 3 * (a / 3)) * (b % 3 + 3 * (b / 3)) = 3 * k := by
              rw [← ha_eq, ← hb_eq]; exact hk
            linear_combination hk'
          have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
          have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
          rcases ha_cases with haC | haC | haC <;> rcases hb_cases with hbC | hbC | hbC <;>
            · rw [haC, hbC] at hrem; omega
      rcases hab_mod with ⟨m_b, hm_b⟩
      have hb_split : b = a₀ + (q : ℤ) * m_b := by linarith
      set m_a : ℤ := a / (q : ℤ)
      have hcong₀ : (q : ℤ) ∣ (-1 - (N₁ : ℤ) * a₀ * a₀) := by
        rcases hcong with ⟨k, hk⟩
        refine ⟨k + (N₁ : ℤ) * (a₀ * m_b + m_a * a₀ + (q : ℤ) * m_a * m_b), ?_⟩
        have hk' : -1 - (N₁ : ℤ) * (a₀ + (q : ℤ) * m_a) * (a₀ + (q : ℤ) * m_b) = (q : ℤ) * k := by
          rw [← ha_split, ← hb_split]; exact hk
        linear_combination hk'
      have hfac : smallDenomElem 15 (by decide) q hq1 a b =
          transGL (m_a : ℝ) * smallDenomElem 15 (by decide) q hq1 a₀ a₀ *
            transGL ((-m_b : ℤ) : ℝ) := by
        dsimp [smallDenomElem]
        have hq_ne : q ≠ 0 := by omega
        have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
        have ht1 : transGL ((a : ℝ) / (q : ℝ)) =
            transGL (m_a : ℝ) * transGL ((a₀ : ℝ) / (q : ℝ)) := by
          rw [← transGL_add]
          congr 1
          have haR : (a : ℝ) = (a₀ : ℝ) + (q : ℝ) * (m_a : ℝ) := by exact_mod_cast ha_split
          rw [haR]; field_simp [hqR_ne]; ring
        have ht2 : transGL (-(b : ℝ) / (q : ℝ)) =
            transGL (-(a₀ : ℝ) / (q : ℝ)) * transGL ((-m_b : ℤ) : ℝ) := by
          rw [← transGL_add]
          congr 1
          have hbR : (b : ℝ) = (a₀ : ℝ) + (q : ℝ) * (m_b : ℝ) := by exact_mod_cast hb_split
          rw [hbR]; push_cast; field_simp [hqR_ne]; ring
        rw [ht1, ht2]
        simp only [mul_assoc]
      have hdet_mb : 0 < (transGL ((-m_b : ℤ) : ℝ)).det.val := by
        rw [transGL_det]; exact zero_lt_one
      rw [hfac, SlashAction.slash_mul, SlashAction.slash_mul,
        eta15_slash_transGL_int m_a,
        eta15_slash_diag_smallDenomElem hq1 hq3 a₀ hcong₀,
        smul_slash_of_det_pos hdet_mb,
        eta15_slash_transGL_int (-m_b)]
  intro g hg
  have hgH : g ∈ H := by rwa [hH_eq]
  rcases hgH with ⟨_, h⟩
  exact h

end Eta15AtkinLehner

section Eta15CuspFormAndDimensionOne

lemma one_mem_strictPeriods_gamma0_15 :
    (1 : ℝ) ∈ ((Gamma0 15).map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (Gamma0 15 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

/-- The Dedekind eta product `F₁₅(z) = η(z) η(3z) η(5z) η(15z)` bundled as a genuine Mathlib
weight-`2` cusp form on `Γ₀(15)`. -/
def eta15CuspForm : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2 where
  toFun := eta15
  slash_action_eq' g hg := by
    have hg_al := gamma0_le_atkinLehnerGroup 15 (by decide) hg
    rw [eta15_slash_atkinLehnerGroup g hg_al]
    have hcd : cosetDivisor ⟨g, hg_al⟩ = 1 :=
      cosetDivisor_eq_of_mem ⟨g, hg_al⟩ ((isAtkinLehnerCoset_one_iff 15 g).mpr hg)
    have hsign :
        ((atkinLehnerSignHom 15 (by decide) squarefree_15 η₁₅ η₁₅_signs ⟨g, hg_al⟩ : ℂˣ) : ℂ) = 1 := by
      change extendSign η₁₅ (cosetDivisor ⟨g, hg_al⟩) = 1
      rw [hcd, extendSign_one]
    rw [hsign, one_smul]
  holo' := eta15_mdifferentiable
  zero_at_cusps' {c} hc := by
    have hc_SL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 15).map (mapGL ℝ))).mp hc
    obtain ⟨γ₀, rfl⟩ := isCusp_SL2Z_iff'.mp hc_SL
    obtain ⟨g, hg_mem, hg_cusp⟩ :=
      exists_atkinLehnerGroup_smul_infty_eq 15 (by decide) squarefree_15 γ₀
    rw [OnePoint.isZeroAt_iff hg_cusp, eta15_slash_atkinLehnerGroup g hg_mem]
    set μ : ℂ :=
      ((atkinLehnerSignHom 15 (by decide) squarefree_15 η₁₅ η₁₅_signs ⟨g, hg_mem⟩ : ℂˣ) : ℂ)
    have hzero : Tendsto eta15 atImInfty (𝓝 0) := eta15_isZeroAtImInfty
    change Tendsto (fun x : ℍ => μ * eta15 x) atImInfty (𝓝 0)
    simpa using hzero.const_mul μ

@[simp]
lemma eta15CuspForm_coe : (eta15CuspForm : ℍ → ℂ) = eta15 := rfl

lemma eta15CuspForm_ne_zero : eta15CuspForm ≠ 0 := by
  intro h0
  have hI : (eta15CuspForm : ℍ → ℂ) UpperHalfPlane.I = 0 := by rw [h0]; rfl
  exact eta15_ne_zero UpperHalfPlane.I hI

lemma eta15CuspForm_slash_canonical (d : ℕ) (hd : d ∣ 15) :
    (eta15CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] canonicalAtkinLehner 15 (by decide) squarefree_15 d hd =
      extendSign η₁₅ d • (eta15CuspForm : ℍ → ℂ) := by
  rw [eta15CuspForm_coe]
  have hmem := canonicalAtkinLehner_mem_group 15 (by decide) squarefree_15 d hd
  rw [eta15_slash_atkinLehnerGroup _ hmem]
  have hcd : cosetDivisor ⟨canonicalAtkinLehner 15 (by decide) squarefree_15 d hd, hmem⟩ = d :=
    cosetDivisor_eq_of_mem _ (canonicalAtkinLehner_mem_coset 15 (by decide) squarefree_15 d hd)
  congr 1
  change extendSign η₁₅ (cosetDivisor ⟨_, hmem⟩) = extendSign η₁₅ d
  rw [hcd]

/-- `atkinLehnerGroup 15` normalizes `(Gamma0 15).map (mapGL ℝ)`. -/
lemma atkinLehnerGroup15_conj_gamma0_mem
    {g : GL (Fin 2) ℝ} (hg : g ∈ atkinLehnerGroup 15 (by decide))
    {γ : GL (Fin 2) ℝ} (hγ : γ ∈ (Gamma0 15).map (mapGL ℝ)) :
    g * γ * g⁻¹ ∈ (Gamma0 15).map (mapGL ℝ) := by
  rcases mem_atkinLehnerGroup_iff.mp hg with ⟨d, hd, hgd⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hγ1 : IsAtkinLehnerCoset 15 1 γ := (isAtkinLehnerCoset_one_iff 15 γ).mpr hγ
  have hsd1 : symmDiv d 1 = d := by
    dsimp [symmDiv]; rw [Nat.gcd_one_right]; simp
  have hsdd : symmDiv d d = 1 := by
    dsimp [symmDiv]; rw [Nat.gcd_self, Nat.div_self hd_pos, mul_one]
  have h1 : IsAtkinLehnerCoset 15 d (g * γ) := by
    rw [← hsd1]; exact isAtkinLehnerCoset_mul hgd hγ1
  have h2 : IsAtkinLehnerCoset 15 1 (g * γ * g⁻¹) := by
    rw [← hsdd]; exact isAtkinLehnerCoset_mul h1 (isAtkinLehnerCoset_inv hgd)
  exact (isAtkinLehnerCoset_one_iff 15 _).mp h2

lemma one_mem_strictPeriods_conj_atkinLehner15
    {g : GL (Fin 2) ℝ} (hg : g ∈ atkinLehnerGroup 15 (by decide)) :
    (1 : ℝ) ∈ (ConjAct.toConjAct g⁻¹ • ((Gamma0 15).map (mapGL ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  exact atkinLehnerGroup15_conj_gamma0_mem hg
    ((Subgroup.mem_strictPeriods_iff).mp one_mem_strictPeriods_gamma0_15)

lemma div_eta15_slash_eq_of_det_one (f : ℍ → ℂ) {g : GL (Fin 2) ℝ} (hdet1 : g.det.val = 1) :
    ((fun z : ℍ => f z / eta15 z) ∣[(0 : ℤ)] g) =
      fun z : ℍ => (f ∣[(2 : ℤ)] g) z / (eta15 ∣[(2 : ℤ)] g) z := by
  ext τ
  rw [slash_apply_of_det_eq_one hdet1, slash_apply_of_det_eq_one hdet1,
    slash_apply_of_det_eq_one hdet1]
  have hden_ne : denom g τ ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2 : ℤ) (denom_ne_zero g τ)
  rw [neg_zero, zpow_zero, mul_one, mul_div_mul_right _ _ hden_ne]

/-- Division by the nowhere-vanishing cusp form `eta15` embeds `S₂(Γ₀(15))` into `M₀(Γ₀(15))`. -/
def divEta15ModularForm (f : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2) :
    ModularForm ((Gamma0 15).map (mapGL ℝ)) 0 where
  toFun z := f z / eta15 z
  slash_action_eq' g hg := by
    have hdet1 := atkinLehnerGroup_det_eq_one (gamma0_le_atkinLehnerGroup 15 (by decide) hg)
    have heta_g : eta15 ∣[(2 : ℤ)] g = eta15 := eta15CuspForm.slash_action_eq' g hg
    rw [div_eta15_slash_eq_of_det_one f hdet1,
      SlashInvariantFormClass.slash_action_eq f g hg, heta_g]
  holo' := f.holo'.div eta15_mdifferentiable eta15_ne_zero
  bdd_at_cusps' {c} hc := by
    have hc_SL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 15).map (mapGL ℝ))).mp hc
    obtain ⟨γ₀, rfl⟩ := isCusp_SL2Z_iff'.mp hc_SL
    obtain ⟨g, hg_mem, hg_cusp⟩ :=
      exists_atkinLehnerGroup_smul_infty_eq 15 (by decide) squarefree_15 γ₀
    rw [OnePoint.isBoundedAt_iff hg_cusp,
      div_eta15_slash_eq_of_det_one f (atkinLehnerGroup_det_eq_one hg_mem),
      eta15_slash_atkinLehnerGroup g hg_mem]
    set μ_u : ℂˣ := atkinLehnerSignHom 15 (by decide) squarefree_15 η₁₅ η₁₅_signs ⟨g, hg_mem⟩
    have hμ_ne : (μ_u : ℂ) ≠ 0 := μ_u.ne_zero
    have hdecay_exp : ((f : ℍ → ℂ) ∣[(2 : ℤ)] g) =O[atImInfty]
        fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im / 1) :=
      CuspFormClass.exp_decay_atImInfty (h := 1) (CuspForm.translate f g) one_pos
        (one_mem_strictPeriods_conj_atkinLehner15 hg_mem)
    have hdecay_exp' : ((f : ℍ → ℂ) ∣[(2 : ℤ)] g) =O[atImInfty]
        fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im) := by
      simpa only [div_one] using hdecay_exp
    have hdecay_eta15 : ((f : ℍ → ℂ) ∣[(2 : ℤ)] g) =O[atImInfty] eta15 :=
      hdecay_exp'.trans exp_isBigO_eta15
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
    obtain ⟨C, hC_ev⟩ := hdecay_eta15.bound
    refine Asymptotics.IsBigO.of_bound (|C| / ‖(μ_u : ℂ)‖) ?_
    filter_upwards [hC_ev] with τ hτ
    simp only [Pi.smul_apply, smul_eq_mul, norm_div, norm_mul, Pi.one_apply, norm_one, mul_one]
    have heta_pos : 0 < ‖eta15 τ‖ := norm_pos_iff.mpr (eta15_ne_zero τ)
    have hμ_pos : 0 < ‖(μ_u : ℂ)‖ := norm_pos_iff.mpr hμ_ne
    have hle : ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] g) τ‖ ≤ |C| * ‖eta15 τ‖ :=
      hτ.trans (mul_le_mul_of_nonneg_right (le_abs_self C) heta_pos.le)
    rw [div_le_iff₀ (mul_pos hμ_pos heta_pos)]
    calc ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] g) τ‖ ≤ |C| * ‖eta15 τ‖ := hle
      _ = (|C| / ‖(μ_u : ℂ)‖) * (‖(μ_u : ℂ)‖ * ‖eta15 τ‖) := by
          field_simp [hμ_pos.ne']

/-- **One-Dimensionality of `S₂(Γ₀(15))`**: every weight-`2` cusp form `f` on `Γ₀(15)` is equal to
`((qExpansion 1 f).coeff 1) • eta15CuspForm`. -/
theorem cuspForm_level15_weight2_eq_smul
    (f : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2) :
    f = ((qExpansion 1 f).coeff 1) • eta15CuspForm := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (divEta15ModularForm f)
  have hf_eq : f = c • eta15CuspForm := by
    ext τ
    have hτ' := congr_fun hc τ
    have hτ : f τ / eta15 τ = c := hτ'
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, eta15CuspForm_coe]
    exact (div_eq_iff (eta15_ne_zero τ)).mp hτ
  have hc_coeff : (qExpansion 1 f).coeff 1 = c := by
    rw [hf_eq]
    have hq_smul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_gamma0_15 c
      eta15CuspForm
    have hcoe_smul : ((c • eta15CuspForm : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        c • (eta15CuspForm : ℍ → ℂ) := rfl
    change (qExpansion 1 ((c • eta15CuspForm : CuspForm _ 2) : ℍ → ℂ)).coeff 1 = c
    rw [hcoe_smul, hq_smul, PowerSeries.coeff_smul, eta15CuspForm_coe,
      eta15_qExpansion_coeff_one, smul_eq_mul, mul_one]
  rwa [hc_coeff]

/-- **Vanishing of `S₂(Γ₀(3))` and `S₂(Γ₀(5))`**: every weight-`2` cusp form on `Γ₀(3)` or `Γ₀(5)`
is identically zero. Proved directly from `cuspForm_level15_weight2_eq_smul` via Fricke conjugation
`w₁₅ * !![1, 0; d, 1] * w₁₅⁻¹ = transGL (-d / 15)`. -/
theorem cuspForm_level3_or_5_weight2_eq_zero
    {d : ℕ} [NeZero d] (hd : d = 3 ∨ d = 5)
    (g : CuspForm ((Gamma0 d).map (mapGL ℝ)) 2) :
    g = 0 := by
  have hd_dvd : d ∣ 15 := by rcases hd with rfl | rfl <;> decide
  have hsub : ((Gamma0 15).map (mapGL ℝ)) ≤ ((Gamma0 d).map (mapGL ℝ)) := by
    rintro x ⟨σ, hσ, rfl⟩
    refine ⟨σ, ?_, rfl⟩
    show σ ∈ Gamma0 d
    rw [Gamma0_mem]
    have h15 : (15 : ℤ) ∣ σ.1 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp (Gamma0_mem.mp hσ)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) h15)
  let c : ℂ := (qExpansion 1 (g.restrict hsub)).coeff 1
  have hg_restr : g.restrict hsub = c • eta15CuspForm :=
    cuspForm_level15_weight2_eq_smul (g.restrict hsub)
  have hg_coe : (g : ℍ → ℂ) = c • eta15 := by
    ext τ
    exact congr_fun (congr_arg DFunLike.coe hg_restr) τ
  let γ_d : SL(2, ℤ) := ⟨!![1, 0; (d : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ_mem : mapGL ℝ γ_d ∈ (Gamma0 d).map (mapGL ℝ) := by
    refine ⟨γ_d, ?_, rfl⟩
    show γ_d ∈ Gamma0 d
    rw [Gamma0_mem]; dsimp [γ_d]; simp
  have hslash_γ : (c • eta15) ∣[(2 : ℤ)] mapGL ℝ γ_d = c • eta15 := by
    rw [← hg_coe]
    exact g.slash_action_eq' _ hγ_mem
  let w₁₅ : GL (Fin 2) ℝ := frickeGL 15 (by decide)
  have hw₁₅_eq_small : w₁₅ = smallDenomElem 15 (by decide) 1 Nat.one_pos 0 0 := by
    dsimp [w₁₅, smallDenomElem]
    simp [transGL_zero]
  have hw₁₅_slash : eta15 ∣[(2 : ℤ)] w₁₅ = (-1 : ℂ) • eta15 := by
    rw [hw₁₅_eq_small]
    exact eta15_slash_diag_smallDenomElem le_rfl (by decide) 0 (by simp)
  have hw₁₅_sq : w₁₅ * w₁₅ = -1 := by
    have hs_ne : Real.sqrt (15 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w₁₅, frickeGL, Matrix.mul_apply, Fin.sum_univ_two, hs_ne]
  have hw_inv : w₁₅⁻¹ = (-1 : GL (Fin 2) ℝ) * w₁₅ := by
    apply mul_left_cancel (a := w₁₅)
    rw [mul_inv_cancel]
    symm
    calc w₁₅ * (-1 * w₁₅) = -(w₁₅ * w₁₅) := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
      _ = 1 := by rw [hw₁₅_sq, neg_neg]
  have hw₁₅_inv_slash : eta15 ∣[(2 : ℤ)] w₁₅⁻¹ = (-1 : ℂ) • eta15 := by
    rw [hw_inv, SlashAction.slash_mul, eta15_slash_neg_one, hw₁₅_slash]
  set r : ℝ := -((d : ℝ) / 15)
  have hconj : w₁₅ * mapGL ℝ γ_d * w₁₅⁻¹ = transGL r := by
    have hs_ne : Real.sqrt (15 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : Real.sqrt (15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hmap : ∀ i j,
        ((mapGL ℝ γ_d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ_d.1 i j : ℝ) :=
      fun _ _ => rfl
    have htr00 : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
    have htr01 : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = r := rfl
    have htr10 : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
    have htr11 : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
    rw [hw_inv]
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, hmap,
        w₁₅, frickeGL_apply_00, frickeGL_apply_01, frickeGL_apply_10, frickeGL_apply_11,
        htr00, htr01, htr10, htr11]
    · dsimp [γ_d, r]; field_simp [hs_ne]; ring
    · dsimp [γ_d, r]; push_cast; field_simp [hs_ne]; ring_nf; rw [hsq]; ring
    · dsimp [γ_d, r]; ring
    · dsimp [γ_d, r]; field_simp [hs_ne]; ring
  have hdet_w : 0 < w₁₅.det.val := by rw [frickeGL_det]; exact zero_lt_one
  have hdet_winv : 0 < w₁₅⁻¹.det.val := by
    rw [map_inv, Units.val_inv_eq_inv_val, frickeGL_det, inv_one]; exact zero_lt_one
  have hdet_γ : 0 < (mapGL ℝ γ_d).det.val := by
    have : (mapGL ℝ γ_d).det.val = 1 := by simp [mapGL]
    rw [this]; exact zero_lt_one
  have hslash_r : (c • eta15) ∣[(2 : ℤ)] transGL r = c • eta15 := by
    rw [← hconj, SlashAction.slash_mul, SlashAction.slash_mul,
      smul_slash_of_det_pos hdet_w, hw₁₅_slash, smul_smul,
      show c * (-1 : ℂ) = -c by ring,
      show (-c) • eta15 = (-1 : ℂ) • (c • eta15) by rw [smul_smul]; ring_nf,
      smul_slash_of_det_pos hdet_γ, hslash_γ,
      smul_slash_of_det_pos hdet_winv, smul_slash_of_det_pos hdet_winv,
      hw₁₅_inv_slash, smul_smul, smul_smul]
    norm_num
  -- Extract `c * Complex.exp (2 * π * i * r) = c` by dividing by `q = exp(2π i τ)` as `Im τ → ∞`
  have hr_eq : ∀ τ : ℍ, c * eta15C ((τ : ℂ) + (r : ℂ)) = c * eta15C (τ : ℂ) := by
    intro τ
    have hv := congr_fun hslash_r τ
    have hdet_tr : 0 < (transGL r).det.val := by rw [transGL_det]; exact zero_lt_one
    rw [smul_slash_of_det_pos hdet_tr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      slash_apply_of_det_eq_one (transGL_det r)] at hv
    have hden : denom (transGL r) τ = 1 := by simp [denom, transGL]
    have hsmul : ((transGL r • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
      rw [coe_smul_of_det_pos hdet_tr, hden, div_one]
      dsimp [num, transGL]; simp
    rw [hden, _root_.one_zpow, mul_one] at hv
    simpa [eta15, hsmul] using hv
  set P_C : ℂ → ℂ := fun z =>
    (∏' n : ℕ, (1 - ModularForm.eta_q n z)) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (3 * z))) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (5 * z))) *
    (∏' n : ℕ, (1 - ModularForm.eta_q n (15 * z)))
  have hq_shift : ∀ τ : ℍ,
      Periodic.qParam 1 ((τ : ℂ) + (r : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) * Periodic.qParam 1 (τ : ℂ) := by
    intro τ
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_add]
    congr 1; ring
  have hcancel_q : ∀ τ : ℍ,
      c * Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) * P_C ((τ : ℂ) + (r : ℂ)) =
        c * P_C (τ : ℂ) := by
    intro τ
    have h1 := hr_eq τ
    rw [eta15C_eq_q_prod, eta15C_eq_q_prod, hq_shift] at h1
    have hq_ne : Periodic.qParam 1 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hq_ne
    dsimp [P_C]
    linear_combination h1
  have htend_shift : Tendsto (fun τ : ℍ => transGL r • τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have him : (UpperHalfPlane.im ∘ fun τ : ℍ => transGL r • τ) = UpperHalfPlane.im := by
      ext τ
      have hdet_tr : 0 < (transGL r).det.val := by rw [transGL_det]; exact zero_lt_one
      have hden : denom (transGL r) τ = 1 := by simp [denom, transGL]
      have hsmul : ((transGL r • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
        rw [coe_smul_of_det_pos hdet_tr, hden, div_one]; dsimp [num, transGL]; simp
      change ((transGL r • τ : ℍ) : ℂ).im = (τ : ℂ).im
      rw [hsmul]; simp
    rw [him]
    exact tendsto_comap
  have hP_rhs : Tendsto (fun τ : ℍ => c * P_C (τ : ℂ)) atImInfty (𝓝 (c * 1)) :=
    tendsto_atImInfty_eta15_factor.const_mul c
  have hP_lhs : Tendsto
      (fun τ : ℍ => c * Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) * P_C ((τ : ℂ) + (r : ℂ)))
      atImInfty (𝓝 (c * Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) * 1)) := by
    have hcomp := (tendsto_atImInfty_eta15_factor.comp htend_shift).const_mul
      (c * Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)))
    refine hcomp.congr (fun τ => ?_)
    have hdet_tr : 0 < (transGL r).det.val := by rw [transGL_det]; exact zero_lt_one
    have hden : denom (transGL r) τ = 1 := by simp [denom, transGL]
    have hsmul : ((transGL r • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
      rw [coe_smul_of_det_pos hdet_tr, hden, div_one]; dsimp [num, transGL]; simp
    simp [P_C, Function.comp_apply, hsmul]
  have hlim_eq : c * Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) * 1 = c * 1 :=
    tendsto_nhds_unique (hP_lhs.congr hcancel_q) hP_rhs
  have hexp_ne_one : Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) ≠ 1 := by
    intro hexp1
    rw [Complex.exp_eq_one_iff] at hexp1
    rcases hexp1 with ⟨n, hn⟩
    have h2pi_ne : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrC : (r : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      linear_combination hn
    have hrR : r = (n : ℝ) := by exact_mod_cast hrC
    have hdR : -(d : ℝ) = 15 * (n : ℝ) := by
      dsimp [r] at hrR; linarith
    have hdZ : -(d : ℤ) = 15 * n := by exact_mod_cast hdR
    rcases hd with rfl | rfl <;> omega
  have hc0 : c = 0 := by
    by_contra hc_ne
    apply hexp_ne_one
    apply mul_left_cancel₀ hc_ne
    linear_combination hlim_eq
  ext τ
  rw [hg_coe, hc0, zero_smul, Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply]

end Eta15CuspFormAndDimensionOne

section Eta15EulerProduct

/-- `q`-expansion Fourier coefficient sequence `A₁₅(n)` of `F₁₅(z) = η(z) η(3z) η(5z) η(15z)`. -/
def A₁₅ (n : ℕ) : ℂ := (qExpansion 1 eta15CuspForm).coeff n

lemma A₁₅_hasPolyGrowth : HasPolyGrowth A₁₅ :=
  (cuspForm_hasPolyGrowth_and_eq_fourierCuspSeries (by decide : (0 : ℤ) < 2)
    one_mem_strictPeriods_gamma0_15 eta15CuspForm).1

lemma fourierCuspSeries_A₁₅ : fourierCuspSeries A₁₅ = (eta15CuspForm : ℍ → ℂ) :=
  (cuspForm_hasPolyGrowth_and_eq_fourierCuspSeries (by decide : (0 : ℤ) < 2)
    one_mem_strictPeriods_gamma0_15 eta15CuspForm).2

lemma A₁₅_zero : A₁₅ 0 = 0 := A₁₅_hasPolyGrowth.1

lemma A₁₅_one : A₁₅ 1 = 1 := eta15_qExpansion_coeff_one

lemma HasPolyGrowth.comp_mul_nat {A : ℕ → ℂ} (hA : HasPolyGrowth A) (p : ℕ) :
    HasPolyGrowth (fun m => A (p * m)) := by
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  refine ⟨by simp [hA0], C * (p : ℝ) ^ B, B, by positivity, fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · dsimp only; rw [zero_mul, hA0, norm_zero]; positivity
  · calc ‖A (p * n)‖ ≤ C * ((p * n : ℕ) : ℝ) ^ B := hbound (p * n) (Nat.mul_pos hp hn)
      _ = (C * (p : ℝ) ^ B) * (n : ℝ) ^ B := by push_cast; ring

lemma HasPolyGrowth.div_of_dvd_nat {A : ℕ → ℂ} (hA : HasPolyGrowth A) (p : ℕ) :
    HasPolyGrowth (fun m => if p ∣ m then A (m / p) else 0) := by
  rcases hA with ⟨hA0, C, B, hC, hbound⟩
  refine ⟨by simp [hA0], C, B, hC, fun n hn => ?_⟩
  dsimp only
  split_ifs with hdiv
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp at hdiv; omega
    · have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp
      have hq_le : (n / p : ℕ) ≤ n := Nat.div_le_self n p
      have hpow_le : ((n / p : ℕ) : ℝ) ^ B ≤ (n : ℝ) ^ B :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq_le) B
      exact (hbound (n / p) hq_pos).trans (mul_le_mul_of_nonneg_left hpow_le hC)
  · rw [norm_zero]; positivity

lemma HasPolyGrowth.linear_comb {A₁ A₂ : ℕ → ℂ}
    (h₁ : HasPolyGrowth A₁) (h₂ : HasPolyGrowth A₂) (c₁ c₂ : ℂ) :
    HasPolyGrowth (fun m => c₁ * A₁ m + c₂ * A₂ m) := by
  rcases h₁ with ⟨h₁0, C₁, B₁, hC₁, hb₁⟩
  rcases h₂ with ⟨h₂0, C₂, B₂, hC₂, hb₂⟩
  refine ⟨by simp [h₁0, h₂0], ‖c₁‖ * C₁ + ‖c₂‖ * C₂, max B₁ B₂, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp₁ : (n : ℝ) ^ B₁ ≤ (n : ℝ) ^ max B₁ B₂ := pow_le_pow_right₀ hn1 (le_max_left _ _)
  have hp₂ : (n : ℝ) ^ B₂ ≤ (n : ℝ) ^ max B₁ B₂ := pow_le_pow_right₀ hn1 (le_max_right _ _)
  calc ‖c₁ * A₁ n + c₂ * A₂ n‖
    _ ≤ ‖c₁ * A₁ n‖ + ‖c₂ * A₂ n‖ := norm_add_le _ _
    _ = ‖c₁‖ * ‖A₁ n‖ + ‖c₂‖ * ‖A₂ n‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖c₁‖ * (C₁ * (n : ℝ) ^ B₁) + ‖c₂‖ * (C₂ * (n : ℝ) ^ B₂) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb₁ n hn) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hb₂ n hn) (norm_nonneg _))
    _ ≤ ‖c₁‖ * (C₁ * (n : ℝ) ^ max B₁ B₂) + ‖c₂‖ * (C₂ * (n : ℝ) ^ max B₁ B₂) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₁ hC₁) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₂ hC₂) (norm_nonneg _))
    _ = (‖c₁‖ * C₁ + ‖c₂‖ * C₂) * (n : ℝ) ^ max B₁ B₂ := by ring

lemma fourierCuspSeries_linear_comb {A₁ A₂ : ℕ → ℂ}
    (h₁ : HasPolyGrowth A₁) (h₂ : HasPolyGrowth A₂) (c₁ c₂ : ℂ) :
    fourierCuspSeries (fun m => c₁ * A₁ m + c₂ * A₂ m) =
      c₁ • fourierCuspSeries A₁ + c₂ • fourierCuspSeries A₂ := by
  ext τ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fourierCuspSeries]
  have hs₁ := fourierCuspTerm_summable h₁ τ.2
  have hs₂ := fourierCuspTerm_summable h₂ τ.2
  have hcongr : (fun n : ℕ => fourierCuspTerm (fun m => c₁ * A₁ m + c₂ * A₂ m) n (τ : ℂ)) =
      fun n : ℕ => c₁ * fourierCuspTerm A₁ n (τ : ℂ) + c₂ * fourierCuspTerm A₂ n (τ : ℂ) := by
    ext n; dsimp [fourierCuspTerm]; ring
  rw [hcongr, (hs₁.mul_left c₁).tsum_add (hs₂.mul_left c₂), tsum_mul_left, tsum_mul_left]

lemma coeff_eq_of_fourierCuspSeries_eq_cuspForm15
    {c : ℕ → ℂ} (hc : HasPolyGrowth c)
    {F : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2}
    (hF : (F : ℍ → ℂ) = fourierCuspSeries c) (m : ℕ) :
    c m = (qExpansion 1 F).coeff m := by
  refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_gamma0_15
    (f := F) (fun τ => ?_) m
  have hsum := (fourierCuspTerm_summable hc τ.2).hasSum
  rw [congr_fun hF τ]
  refine hsum.congr_fun (fun n => ?_)
  dsimp [fourierCuspTerm]
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 2; ring

lemma prime_dvd_15_iff {p : ℕ} (hp : p.Prime) : p ∣ 15 ↔ p = 3 ∨ p = 5 := by
  constructor
  · intro hp15
    have hmul : p ∣ 3 * 5 := hp15
    rcases hp.dvd_mul.mp hmul with h3 | h5
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hp.ne_one)
  · rintro (rfl | rfl) <;> decide

/-- Vanishing of the prime degeneracy trace of `eta15CuspForm` to `Γ₀(15 / p)` for every `p ∣ 15`. -/
theorem eta15CuspForm_trace_eq_zero {p : ℕ} (hp : p.Prime) (hp15 : p ∣ 15) :
    letI : NeZero (15 / p) :=
      ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by decide) hp15) hp.pos)⟩
    letI : ((Gamma0 15).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (15 / p)).map (mapGL ℝ)) :=
      isFiniteRelIndex_of_isArithmetic _ _
    CuspForm.trace ((Gamma0 (15 / p)).map (mapGL ℝ)) eta15CuspForm = 0 := by
  let _ : NeZero (15 / p) :=
    ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by decide) hp15) hp.pos)⟩
  let _ : ((Gamma0 15).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (15 / p)).map (mapGL ℝ)) :=
    isFiniteRelIndex_of_isArithmetic _ _
  have hd : 15 / p = 3 ∨ 15 / p = 5 := by
    rcases (prime_dvd_15_iff hp).mp hp15 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact cuspForm_level3_or_5_weight2_eq_zero hd _

/-- Ramified `U_p`-eigenform law for `A₁₅`: for every prime `p ∣ 15` and every `m : ℕ`,
`A₁₅ (p * m) = (-η₁₅ p) * A₁₅ m`, and `A₁₅ p = -η₁₅ p * p^(1 - 1)`. -/
lemma A₁₅_ramified_mul {p : ℕ} (hp : p.Prime) (hp15 : p ∣ 15) :
    (∀ m : ℕ, A₁₅ (p * m) = (-η₁₅ p) * A₁₅ m) ∧
      A₁₅ p = -η₁₅ p * (p : ℂ) ^ (1 - 1) := by
  let _ : NeZero (15 / p) :=
    ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by decide) hp15) hp.pos)⟩
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hAL_p : (eta15CuspForm : ℍ → ℂ) ∣[((2 * 1 : ℕ) : ℤ)]
      canonicalAtkinLehner 15 (by decide) squarefree_15 p hp15 =
      η₁₅ p • (eta15CuspForm : ℍ → ℂ) := by
    rw [show ((2 * 1 : ℕ) : ℤ) = (2 : ℤ) by decide,
      eta15CuspForm_slash_canonical p hp15, extendSign_prime hp]
  have htr_add := newform_trace_eq_add_up (N := 15) (m_k := 1) (by decide) squarefree_15
    hp hp15 A₁₅_hasPolyGrowth eta15CuspForm fourierCuspSeries_A₁₅.symm hAL_p
  have htr_zero := eta15CuspForm_trace_eq_zero hp hp15
  rw [htr_zero, FunLike.coe_zero] at htr_add
  have hpow1 : ((p : ℂ) ^ 1)⁻¹ * (p : ℂ) = 1 := by simp [hpC_ne]
  rw [hpow1] at htr_add
  have hη_sq : η₁₅ p * η₁₅ p = 1 := by
    rcases η₁₅_signs p hp hp15 with h | h <;> simp [h]
  have hseries_eq :
      (((-η₁₅ p) • eta15CuspForm : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        fourierCuspSeries (fun m => A₁₅ (p * m)) := by
    ext τ
    have hτ := congr_fun htr_add τ
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      FunLike.coe_smul] at hτ ⊢
    calc (-η₁₅ p) * (eta15CuspForm : ℍ → ℂ) τ
      _ = (-η₁₅ p) * (-(η₁₅ p * fourierCuspSeries (fun m => A₁₅ (p * m)) τ)) := by
          congr 1; linear_combination hτ.symm
      _ = (η₁₅ p * η₁₅ p) * fourierCuspSeries (fun m => A₁₅ (p * m)) τ := by ring
      _ = fourierCuspSeries (fun m => A₁₅ (p * m)) τ := by rw [hη_sq, one_mul]
  have hmul : ∀ m : ℕ, A₁₅ (p * m) = (-η₁₅ p) * A₁₅ m := by
    intro m
    have hc1 := coeff_eq_of_fourierCuspSeries_eq_cuspForm15
      (A₁₅_hasPolyGrowth.comp_mul_nat p) hseries_eq m
    rw [hc1]
    have hcoe_smul : (((-η₁₅ p) • eta15CuspForm : CuspForm _ 2) : ℍ → ℂ) =
        (-η₁₅ p) • (eta15CuspForm : ℍ → ℂ) := rfl
    change A₁₅ (p * m) = _ at hc1
    change (qExpansion 1 (((-η₁₅ p) • eta15CuspForm : CuspForm _ 2) : ℍ → ℂ)).coeff m = _
    rw [hcoe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_gamma0_15
      (-η₁₅ p) eta15CuspForm, PowerSeries.coeff_smul, smul_eq_mul]
    rfl
  have hmul_eigen : ∀ m : ℕ, A₁₅ (p * m) = A₁₅ p * A₁₅ m := by
    intro m
    have h1 := hmul 1
    rw [mul_one, A₁₅_one, mul_one] at h1
    rw [hmul m, ← h1]
  have hAp : A₁₅ p = -η₁₅ p * (p : ℂ) ^ (1 - 1) :=
    ramified_coeff_of_newform_trace_eq_zero (N := 15) (m_k := 1) (by decide) squarefree_15
      le_rfl hp hp15 A₁₅_hasPolyGrowth (η₁₅_signs p hp hp15) hmul_eigen
      eta15CuspForm eta15CuspForm_ne_zero fourierCuspSeries_A₁₅.symm hAL_p htr_zero
  exact ⟨hmul, hAp⟩

/-- Unramified `T_p`-eigenform law for `A₁₅`: for every prime `p ∤ 15` and every `m : ℕ`,
`A₁₅ (p * m) + p * (if p ∣ m then A₁₅ (m / p) else 0) = A₁₅ p * A₁₅ m`. -/
lemma A₁₅_unramified_hecke {p : ℕ} (hp : p.Prime) (hp_not_15 : ¬(p ∣ 15)) (m : ℕ) :
    A₁₅ (p * m) + (p : ℂ) * (if p ∣ m then A₁₅ (m / p) else 0) = A₁₅ p * A₁₅ m := by
  let Tp : CuspForm ((Gamma0 15).map (mapGL ℝ)) 2 :=
    unramifiedHeckeCuspForm (M := 15) (m_k := 1) hp eta15CuspForm
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let B_p : ℕ → ℂ := fun k => A₁₅ (p * k) + (p : ℂ) * (if p ∣ k then A₁₅ (k / p) else 0)
  have hBp_poly : HasPolyGrowth B_p := by
    have h1 := A₁₅_hasPolyGrowth.comp_mul_nat p
    have h2 := A₁₅_hasPolyGrowth.div_of_dvd_nat p
    simpa [B_p, one_mul] using HasPolyGrowth.linear_comb h1 h2 1 (p : ℂ)
  have hTp_coe : (Tp : ℍ → ℂ) = fourierCuspSeries B_p := by
    have hcoe := unramifiedHeckeCuspForm_coe_eq (M := 15) (m_k := 1) (by decide)
      hp hp_not_15 A₁₅_hasPolyGrowth eta15CuspForm fourierCuspSeries_A₁₅.symm
    have hpow1 : ((p : ℂ) ^ 1)⁻¹ * (p : ℂ) = 1 := by simp [hpC_ne]
    rw [show (Tp : ℍ → ℂ) = (unramifiedHeckeCuspForm (M := 15) (m_k := 1) hp eta15CuspForm : ℍ → ℂ)
      from rfl, hcoe, hpow1, pow_one]
    have hlin := fourierCuspSeries_linear_comb
      (A₁₅_hasPolyGrowth.comp_mul_nat p) (A₁₅_hasPolyGrowth.div_of_dvd_nat p) 1 (p : ℂ)
    simpa [B_p, one_mul] using hlin.symm
  have hTp_coeff : ∀ k : ℕ, (qExpansion 1 Tp).coeff k = B_p k :=
    fun k => (coeff_eq_of_fourierCuspSeries_eq_cuspForm15 hBp_poly hTp_coe k).symm
  have hTp_coeff1 : (qExpansion 1 Tp).coeff 1 = A₁₅ p := by
    rw [hTp_coeff 1]
    dsimp [B_p]
    simp [hp.not_dvd_one]
  have hTp_smul : Tp = (A₁₅ p) • eta15CuspForm := by
    have h1 := cuspForm_level15_weight2_eq_smul Tp
    rwa [hTp_coeff1] at h1
  have hcoeff_m : (qExpansion 1 Tp).coeff m = A₁₅ p * A₁₅ m := by
    rw [hTp_smul]
    have hcoe_smul : (((A₁₅ p) • eta15CuspForm : CuspForm _ 2) : ℍ → ℂ) =
        (A₁₅ p) • (eta15CuspForm : ℍ → ℂ) := rfl
    change (qExpansion 1 (((A₁₅ p) • eta15CuspForm : CuspForm _ 2) : ℍ → ℂ)).coeff m = _
    rw [hcoe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_gamma0_15
      (A₁₅ p) eta15CuspForm, PowerSeries.coeff_smul, smul_eq_mul]
    rfl
  change B_p m = A₁₅ p * A₁₅ m
  rw [← hTp_coeff m, hcoeff_m]

lemma A₁₅_prime_pow_mul_of_not_dvd {p : ℕ} (hp : p.Prime) {m : ℕ} (hpm : ¬(p ∣ m)) :
    ∀ r : ℕ, A₁₅ (p ^ r * m) = A₁₅ (p ^ r) * A₁₅ m := by
  by_cases hp15 : p ∣ 15
  · have hram := (A₁₅_ramified_mul hp hp15).1
    intro r
    induction r with
    | zero => simp [A₁₅_one]
    | succ r ih =>
      rw [pow_succ', mul_assoc, hram (p ^ r * m), ih, ← mul_assoc, ← hram (p ^ r)]
  · intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      match r with
      | 0 => simp [A₁₅_one]
      | 1 =>
        rw [pow_one]
        have hu := A₁₅_unramified_hecke hp hp15 m
        simp only [hpm, ↓reduceIte, mul_zero, add_zero] at hu
        exact hu
      | k + 2 =>
        have hu_m := A₁₅_unramified_hecke hp hp15 (p ^ (k + 1) * m)
        have hdvd1 : p ∣ p ^ (k + 1) * m := ⟨p ^ k * m, by rw [pow_succ']; ring⟩
        have hdiv1 : (p ^ (k + 1) * m) / p = p ^ k * m := by
          rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        have hmul1 : p * (p ^ (k + 1) * m) = p ^ (k + 2) * m := by
          rw [← mul_assoc, ← pow_succ']
        rw [hmul1] at hu_m
        simp only [hdvd1, ↓reduceIte, hdiv1] at hu_m
        have hu_1 := A₁₅_unramified_hecke hp hp15 (p ^ (k + 1))
        have hdvd2 : p ∣ p ^ (k + 1) := ⟨p ^ k, by rw [pow_succ']⟩
        have hdiv2 : p ^ (k + 1) / p = p ^ k := by
          rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
        have hmul2 : p * p ^ (k + 1) = p ^ (k + 2) := (pow_succ' p (k + 1)).symm
        rw [hmul2] at hu_1
        simp only [hdvd2, ↓reduceIte, hdiv2] at hu_1
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        linear_combination hu_m - A₁₅ m * hu_1 + A₁₅ p * ih1 - (p : ℂ) * ih0

/-- **Full Degree-2 Euler Product for `F₁₅(z) = η(z) η(3z) η(5z) η(15z)`**:
`A₁₅` satisfies `IsDegreeTwoEulerProduct 15 1 A₁₅ η₁₅` across all unramified primes `p ∤ 15` and
both ramified primes `p ∈ {3, 5}` (`A₁₅ 3 = -1`, `A₁₅ 5 = +1`). -/
theorem isDegreeTwoEulerProduct_A15 : IsDegreeTwoEulerProduct 15 1 A₁₅ η₁₅ where
  zero := A₁₅_zero
  one := A₁₅_one
  mul_coprime := by
    intro a b hcop
    induction a using Nat.strong_induction_on generalizing b with
    | h a ih =>
      rcases eq_or_ne a 0 with rfl | ha0
      · have hb1 : b = 1 := by simpa using hcop.gcd_eq_one
        simp [hb1, A₁₅_zero, A₁₅_one]
      · rcases eq_or_ne a 1 with rfl | ha1
        · simp [A₁₅_one]
        · let p : ℕ := a.minFac
          have hp : p.Prime := Nat.minFac_prime ha1
          have hpa : p ∣ a := Nat.minFac_dvd a
          let r : ℕ := a.factorization p
          let a' : ℕ := a / p ^ r
          have hsplit : p ^ r * a' = a := Nat.ordProj_mul_ordCompl_eq_self a p
          have hpa' : ¬(p ∣ a') := Nat.not_dvd_ordCompl hp ha0
          have hr_pos : 0 < r := hp.factorization_pos_of_dvd ha0 hpa
          have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr_pos.ne'
          have ha'_pos : 0 < a' :=
            Nat.pos_of_ne_zero fun h0 => ha0 (by rw [h0, mul_zero] at hsplit; exact hsplit.symm)
          have ha'_lt : a' < a := by
            rw [← hsplit]
            exact lt_mul_of_one_lt_left ha'_pos hpr_gt1
          have hpb : ¬(p ∣ b) := by
            intro hdiv
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hdiv)
          have hp_a'b : ¬(p ∣ a' * b) := by
            intro hdiv
            rcases hp.dvd_mul.mp hdiv with h1 | h2
            · exact hpa' h1
            · exact hpb h2
          have hcop_a'b : Nat.Coprime a' b :=
            hcop.coprime_dvd_left ⟨p ^ r, by rw [← hsplit, mul_comm]⟩
          calc A₁₅ (a * b)
            _ = A₁₅ (p ^ r * (a' * b)) := by rw [← hsplit, mul_assoc]
            _ = A₁₅ (p ^ r) * A₁₅ (a' * b) := A₁₅_prime_pow_mul_of_not_dvd hp hp_a'b r
            _ = A₁₅ (p ^ r) * (A₁₅ a' * A₁₅ b) := by rw [ih a' ha'_lt hcop_a'b]
            _ = (A₁₅ (p ^ r) * A₁₅ a') * A₁₅ b := by ring
            _ = A₁₅ a * A₁₅ b := by rw [← A₁₅_prime_pow_mul_of_not_dvd hp hpa' r, hsplit]
  ramified_prime := fun {p} hp hp15 => by
    obtain ⟨hmul, hAp⟩ := A₁₅_ramified_mul hp hp15
    refine ⟨hAp, fun r => ?_⟩
    have h1 := hmul 1
    rw [mul_one, A₁₅_one, mul_one] at h1
    rw [pow_succ', hmul (p ^ r), ← h1]
  unramified_prime := fun {p} hp hp_not_15 r => by
    have hu := A₁₅_unramified_hecke hp hp_not_15 (p ^ (r + 1))
    have hdvd : p ∣ p ^ (r + 1) := ⟨p ^ r, by rw [pow_succ']⟩
    have hdiv : p ^ (r + 1) / p = p ^ r := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    have hmul : p * p ^ (r + 1) = p ^ (r + 2) := (pow_succ' p (r + 1)).symm
    rw [hmul] at hu
    simp only [hdvd, ↓reduceIte, hdiv] at hu
    change A₁₅ (p ^ (r + 2)) = A₁₅ p * A₁₅ (p ^ (r + 1)) - (p : ℂ) ^ 1 * A₁₅ (p ^ r)
    rw [pow_one]
    linear_combination hu

lemma A₁₅_three : A₁₅ 3 = -1 := by
  have h := (isDegreeTwoEulerProduct_A15.ramified_prime (by decide : Nat.Prime 3) (by decide)).1
  dsimp [η₁₅] at h
  simpa using h

lemma A₁₅_five : A₁₅ 5 = 1 := by
  have h := (isDegreeTwoEulerProduct_A15.ramified_prime (by decide : Nat.Prime 5) (by decide)).1
  dsimp [η₁₅] at h
  norm_num at h
  exact h

end Eta15EulerProduct

section QuadCharMod3

/-- Computable evaluation function for the unique primitive quadratic Dirichlet character modulo `3`:
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def quadCharMod3Fun : Fin 3 → ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- The unique primitive quadratic Dirichlet character modulo `3`, sending `0 ↦ 0`, `1 ↦ 1`,
`2 ↦ -1` (`gcd(3, 15) = 3 > 1`, `3 ≤ ⌊√15⌋ = 3`). -/
def quadCharMod3 : DirichletCharacter ℂ 3 where
  toFun := quadCharMod3Fun
  map_one' := rfl
  map_mul' x y := by
    change Fin 3 at x y
    fin_cases x <;> fin_cases y <;>
      norm_num [quadCharMod3Fun, show ∀ a b : ZMod 3, a * b = Fin.mul a b from fun _ _ => rfl,
        Fin.mul_def] <;> rfl
  map_nonunit' x hx := by
    fin_cases x
    · rfl
    · exfalso; exact hx isUnit_one
    · exfalso; exact hx ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

lemma quadCharMod3_ne_one : quadCharMod3 ≠ 1 := by
  intro h1
  have hval := congr_fun (congr_arg DFunLike.coe h1) (2 : ZMod 3)
  have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  rw [MulChar.one_apply hu2] at hval
  have hq2 : quadCharMod3 (2 : ZMod 3) = -1 := rfl
  rw [hq2] at hval
  norm_num at hval

theorem quadCharMod3_isPrimitive : quadCharMod3.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : quadCharMod3.conductor ∣ 3 := quadCharMod3.conductor_dvd_level
  have hne1 : quadCharMod3.conductor ≠ 1 :=
    fun hc1 => quadCharMod3_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd).resolve_left hne1

end QuadCharMod3

end TruthMines.SquarefreeSmallConductorConverse
end
