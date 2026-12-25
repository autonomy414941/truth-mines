module

public import TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb.Coercivity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Desvillettes–Villani weighted Fisher-information coercivity (full range `γ ∈ [-3, 1]`)

This module proves the three main coercive entropy-dissipation lower bounds in terms of weighted
and relative Fisher information:

* **Soft and Coulomb potentials (`γ ∈ [-3, 0]`, including true Coulomb `γ = -3`)**
  (`dv_fisher_coercivity_soft_coulomb`): explicit constants `C₁ > 0`, `C₂ ≥ 0` depending only on
  `(M₀, M₁, E₀, H₀, γ)` such that `weightedFisherInfo γ f` is finite and
  `C₁ * weightedFisherInfo γ f - C₂ ≤ landauEntropyDissipation γ f`.
* **Hard potentials (`γ ∈ [0, 1]`)** (`landau_dissipation_eq_convolved_sub_drift`,
  `dv_fisher_coercivity_hard`): exact divergence-form expansion via Proposition 4 (Bochner form
  with `hconv`) and global `C¹` regularity of `a^γ` and `b^γ`, yielding finiteness of
  `weightedFisherInfo γ f` and
  `dvCoercivityConst M₀ E₀ H₀ γ * weightedFisherInfo γ f - 2 (γ + 3) (M₁² + 4 M₁ E₀) ≤ D_L^γ(f)`.
* **Maxwell molecules (`γ = 0`, Desvillettes–Villani 2000, Part II, Theorem 1)**
  (`relativeFisherInfo_eq_integral_log_ratio`, `relativeFisherInfo_nonneg`,
  `dv_maxwell_fisher_coercivity`): zero-deficit inequality (not claimed sharp-constant) yielding
  finiteness of `fisherInfo f` and
  `(mass f * covEigLower M₀ M₁ E₀ H₀ 0 / 2) * relativeFisherInfo f ≤ landauEntropyDissipation 0 f`.

## References

* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part I*, Comm. Partial Differential Equations 25 (2000), 179–259.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part II*, Comm. Partial Differential Equations 25 (2000), 261–298 (Theorem 1).
* L. Desvillettes, *Entropy dissipation estimates for the Landau equation in the Coulomb case and
  applications*, J. Funct. Anal. 269 (2015), 1359–1403 (arXiv:1408.6025).
* K. Carrapatoso, L. Desvillettes, and L. He, *Estimates for the large time behavior of the
  Landau equation in the Coulomb case* (arXiv:1510.08704).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace Matrix ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-! ### Soft and Coulomb potentials (`γ ∈ [-3, 0]`) -/

/-- Explicit lower bound on `∫ (1 + ‖w‖²)^(-3/2) f(w) dw`. -/
def softWeightMassLower (M₀ E₀ : ℝ) : ℝ :=
  (1 + nonconcRadius E₀ (M₀ / 2) ^ 2) ^ (-(3 : ℝ) / 2) * (M₀ / 2)

/-- Explicit positive coefficient `C₁` in `dv_fisher_coercivity_soft_coulomb`. -/
def softCoercivityC1 (M₀ M₁ E₀ H₀ γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (γ / 2 - 2) * (softWeightMassLower M₀ E₀ * covEigLower M₀ M₁ E₀ H₀ (-(3 : ℝ) / 2))

/-- Explicit additive constant `C₂` in `dv_fisher_coercivity_soft_coulomb`. -/
def softCoercivityC2 (M₀ M₁ E₀ H₀ γ : ℝ) : ℝ :=
  let mMin := softWeightMassLower M₀ E₀
  let sMin := mMin * covEigLower M₀ M₁ E₀ H₀ (-(3 : ℝ) / 2)
  let uMax := (M₁ + E₀) / mMin
  let cLin := 3 * (1 + uMax) * (M₁ + E₀)
  let cQuad := 3 * (2 + 2 * uMax ^ 2) * (M₁ + E₀)
  let Bmax := 2 * cLin + M₁
  let Amax := Bmax * uMax + 2 * cQuad
  (2 : ℝ) ^ (γ / 2 - 2) * (12 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin)

theorem softWeightMassLower_pos {M₀ E₀ : ℝ} (hM₀ : 0 < M₀) :
    0 < softWeightMassLower M₀ E₀ := by
  unfold softWeightMassLower
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (half_pos hM₀)

theorem softCoercivityC1_pos {M₀ M₁ E₀ H₀ γ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    0 < softCoercivityC1 M₀ M₁ E₀ H₀ γ := by
  unfold softCoercivityC1
  have h1 : 0 < (2 : ℝ) ^ (γ / 2 - 2) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < softWeightMassLower M₀ E₀ := softWeightMassLower_pos hM₀
  have h3 : 0 < covEigLower M₀ M₁ E₀ H₀ (-(3 : ℝ) / 2) := covEigLower_pos hM₀ hM₁
  positivity

theorem softCoercivityC2_nonneg {M₀ M₁ E₀ H₀ γ : ℝ}
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hE₀ : 0 ≤ E₀) :
    0 ≤ softCoercivityC2 M₀ M₁ E₀ H₀ γ := by
  unfold softCoercivityC2
  have h1 : 0 < (2 : ℝ) ^ (γ / 2 - 2) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < softWeightMassLower M₀ E₀ := softWeightMassLower_pos hM₀
  have h3 : 0 < covEigLower M₀ M₁ E₀ H₀ (-(3 : ℝ) / 2) := covEigLower_pos hM₀ hM₁
  positivity

theorem contDiff_one_add_norm_sq_rpow (α : ℝ) :
    ContDiff ℝ 1 (fun w : V3 => (1 + ‖w‖ ^ 2) ^ α) := by
  have hbase : ContDiff ℝ 1 (fun w : V3 => 1 + ‖w‖ ^ 2) :=
    contDiff_const.add (by
      have heq : (fun w : V3 => ‖w‖ ^ 2) = fun w : V3 => ∑ i : Fin 3, (w i) ^ 2 := by
        ext w; exact EuclideanSpace.real_norm_sq_eq w
      rw [heq]
      exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2)
  exact hbase.rpow_const_of_ne (fun w => by positivity)

theorem hasFDerivAt_one_add_norm_sq_rpow (α : ℝ) (w : V3) :
    HasFDerivAt (fun z : V3 => (1 + ‖z‖ ^ 2) ^ α)
      ((2 * α * (1 + ‖w‖ ^ 2) ^ (α - 1)) • innerSL ℝ w) w := by
  have h1 : HasFDerivAt (fun z : V3 => 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    refine ((hasFDerivAt_const (1 : ℝ) w).add
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_fderiv ?_
    ext v; simp
  have h2 : HasDerivAt (fun t : ℝ => t ^ α) (α * (1 + ‖w‖ ^ 2) ^ (α - 1)) (1 + ‖w‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  refine (h2.comp_hasFDerivAt w h1).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem abs_partial_eta_le (w : V3) (k : Fin 3) :
    |fderiv ℝ (fun z : V3 => (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) w (EuclideanSpace.single k 1)| ≤ 3 := by
  rw [(hasFDerivAt_one_add_norm_sq_rpow (-(3 : ℝ) / 2) w).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hbase : 1 ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
  have hwk : |w k| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k
  have hwk' : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  have hpow : (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1) * (1 + ‖w‖ ^ 2) ≤ 1 := by
    have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
    calc (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1) * (1 + ‖w‖ ^ 2)
        = (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1 + 1) := by
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ = (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) := by ring_nf
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  rw [abs_mul, show 2 * (-(3 : ℝ) / 2) = -3 by norm_num, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc 3 * (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1) * |w k|
      ≤ 3 * ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2 - 1) * (1 + ‖w‖ ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hwk.trans hwk') (Real.rpow_nonneg (by positivity) _))
          (by norm_num)
    _ ≤ 3 * 1 := by gcongr
    _ = 3 := mul_one 3

/-- Lower bound on `‖v - w‖^γ` for `γ ≤ 0` and `v ≠ w`:
`2^(γ/2) (1 + ‖v‖²)^(γ/2) (1 + ‖w‖²)^(γ/2) ≤ ‖v - w‖^γ`. -/
theorem norm_sub_rpow_ge_product {γ : ℝ} (hγ : γ ≤ 0) {v w : V3} (hvw : v ≠ w) :
    (2 : ℝ) ^ (γ / 2) * (1 + ‖v‖ ^ 2) ^ (γ / 2) * (1 + ‖w‖ ^ 2) ^ (γ / 2) ≤ ‖v - w‖ ^ γ := by
  have hpos : 0 < ‖v - w‖ ^ 2 := by positivity [sub_ne_zero.2 hvw]
  have hsq : ‖v - w‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    have htri : ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
    have h1 : ‖v - w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖v‖ * ‖w‖)]
  have h := Real.rpow_le_rpow_of_nonpos hpos hsq (show γ / 2 ≤ 0 by linarith)
  rw [← Real.rpow_two ‖v - w‖, ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * (γ / 2) = γ by ring] at h
  rwa [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity)] at h

theorem mass_eta_lower {f : V3 → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hf : Integrable f) (hE : Integrable fun w : V3 => ‖w‖ ^ 2 * f w)
    {M₀ E₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hE_le : energy f ≤ E₀) :
    softWeightMassLower M₀ E₀ ≤ mass (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f w) := by
  set R := nonconcRadius E₀ (M₀ / 2)
  have hR1 : 1 ≤ R := one_le_nonconcRadius E₀ (M₀ / 2)
  have htail : ∫ w in (ball (0 : V3) R)ᶜ, f w ≤ M₀ / 2 := by
    have hRsq : 3 * E₀ / (M₀ / 2) ≤ R ^ 2 := by
      calc 3 * E₀ / (M₀ / 2) = Real.sqrt (3 * E₀ / (M₀ / 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hpt : ∀ w ∈ (ball (0 : V3) R)ᶜ, f w ≤ (R ^ 2)⁻¹ * (‖w‖ ^ 2 * f w) := by
      intro w hw
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
      have h1 : 1 ≤ (R ^ 2)⁻¹ * ‖w‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by linarith) hw 2
      nlinarith [hf0 w]
    calc ∫ w in (ball (0 : V3) R)ᶜ, f w
        ≤ ∫ w in (ball (0 : V3) R)ᶜ, (R ^ 2)⁻¹ * (‖w‖ ^ 2 * f w) :=
          setIntegral_mono_on hf.integrableOn (hE.const_mul _).integrableOn
            measurableSet_ball.compl hpt
      _ = (R ^ 2)⁻¹ * ∫ w in (ball (0 : V3) R)ᶜ, ‖w‖ ^ 2 * f w := integral_const_mul _ _
      _ ≤ (R ^ 2)⁻¹ * energy f := by
          gcongr
          exact setIntegral_le_integral hE (ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (hf0 w))
      _ ≤ (R ^ 2)⁻¹ * E₀ := by gcongr
      _ ≤ M₀ / 2 := by
          rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
          have h := (div_le_iff₀ (half_pos hM₀)).1 hRsq
          nlinarith
  have hball : M₀ / 2 ≤ ∫ w in ball (0 : V3) R, f w := by
    have hsp := integral_add_compl (measurableSet_ball (x := (0 : V3)) (ε := R)) hf
    change _ + _ = mass f at hsp
    linarith
  have hh_int : Integrable (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f w) :=
    hf.mono' ((contDiff_one_add_norm_sq_rpow _).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf0 w))]
        exact mul_le_of_le_one_left (hf0 w)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖w‖]) (by norm_num)))
  calc softWeightMassLower M₀ E₀
      = (1 + R ^ 2) ^ (-(3 : ℝ) / 2) * (M₀ / 2) := rfl
    _ ≤ (1 + R ^ 2) ^ (-(3 : ℝ) / 2) * ∫ w in ball (0 : V3) R, f w := by gcongr
    _ = ∫ w in ball (0 : V3) R, (1 + R ^ 2) ^ (-(3 : ℝ) / 2) * f w := (integral_const_mul _ _).symm
    _ ≤ ∫ w in ball (0 : V3) R, (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f w := by
        refine setIntegral_mono_on (hf.const_mul _).integrableOn hh_int.integrableOn
          measurableSet_ball fun w hw => ?_
        have hwlt : ‖w‖ < R := mem_ball_zero_iff.1 hw
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith [pow_le_pow_left₀ (norm_nonneg w) hwlt.le 2]) (by norm_num))
          (hf0 w)
    _ ≤ mass (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f w) :=
        setIntegral_le_integral hh_int
          (ae_of_all _ fun w => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf0 w))

private lemma continuous_crossComp_of_continuous {g : V3 → V3} (hg : Continuous g) (i j : Fin 3) :
    Continuous fun p : V3 × V3 => crossComp (p.1 - p.2) (g p.1 - g p.2) i j := by
  have hsub1 : Continuous fun p : V3 × V3 => p.1 - p.2 := continuous_fst.sub continuous_snd
  have hsub2 : Continuous fun p : V3 × V3 => g p.1 - g p.2 :=
    (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  change Continuous fun p : V3 × V3 => (p.1 - p.2) i * (g p.1 - g p.2) j -
    (p.1 - p.2) j * (g p.1 - g p.2) i
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsub1).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hsub2)).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hsub1).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsub2))

private lemma crossComp_sq_le_sum_lt (z g : V3) (i j : Fin 3) :
    crossComp z g i j ^ 2 ≤
      crossComp z g 0 1 ^ 2 + crossComp z g 0 2 ^ 2 + crossComp z g 1 2 ^ 2 := by
  have h01 : 0 ≤ (z 0 * g 1 - z 1 * g 0) ^ 2 := sq_nonneg _
  have h02 : 0 ≤ (z 0 * g 2 - z 2 * g 0) ^ 2 := sq_nonneg _
  have h12 : 0 ≤ (z 1 * g 2 - z 2 * g 1) ^ 2 := sq_nonneg _
  have heq : crossComp z g 0 1 ^ 2 + crossComp z g 0 2 ^ 2 + crossComp z g 1 2 ^ 2 =
      (z 0 * g 1 - z 1 * g 0) ^ 2 + (z 0 * g 2 - z 2 * g 0) ^ 2 + (z 1 * g 2 - z 2 * g 1) ^ 2 := rfl
  rw [heq]
  fin_cases i <;> fin_cases j <;>
    change (_ * _ - _ * _) ^ 2 ≤ _ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | (have h0 : ∀ a : ℝ, (a - a) ^ 2 = 0 := fun a => by ring
       rw [h0]; linarith only [h01, h02, h12])
    | (have hs : ∀ a b : ℝ, (a - b) ^ 2 = (b - a) ^ 2 := fun a b => by ring
       linarith only [h01, h02, h12, hs (z 1 * g 0) (z 0 * g 1),
         hs (z 2 * g 0) (z 0 * g 2), hs (z 2 * g 1) (z 1 * g 2)])

private lemma landauDissipationDensity_comp_linearIsometryEquiv (γ : ℝ) (O : V3 ≃ₗᵢ[ℝ] V3)
    (f : V3 → ℝ) (p : V3 × V3) :
    landauDissipationDensity γ (fun v => f (O v)) p =
      landauDissipationDensity γ f (O p.1, O p.2) := by
  unfold landauDissipationDensity
  have hlog : ∀ v, gradient (fun z => Real.log (f (O z))) v =
      O.symm (gradient (fun z => Real.log (f z)) (O v)) := fun v =>
    gradient_comp_linearIsometryEquiv O (fun z => Real.log (f z)) v
  rw [hlog p.1, hlog p.2, ← O.symm.map_sub]
  have hsub : p.1 - p.2 = O.symm (O p.1 - O p.2) := by
    rw [O.symm.map_sub, O.symm_apply_apply, O.symm_apply_apply]
  rw [hsub, landauQuadForm_linearIsometryEquiv]

/-- Pairwise off-diagonal lower bound and directional integrability for soft and Coulomb potentials
(`γ ∈ [-3, 0]`), bounding the residual error from `weighted_cross_comp_sq_lb` in terms of
`(M₀, M₁, E₀, H₀, γ)`. -/
private lemma soft_coulomb_pair_lb {γ : ℝ} (hγ_hi : γ ≤ 0)
    {f' : V3 → ℝ} (hf'_c1 : ContDiff ℝ 1 f') (hf'_pos : ∀ v, 0 < f' v)
    (hf'_int : Integrable f') (hE' : Integrable fun v : V3 => ‖v‖ ^ 2 * f' v)
    {M₀ M₁ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hE₀ : 0 ≤ E₀)
    (hmass_f' : mass f' ≤ M₁) (hE_f' : energy f' ≤ E₀)
    (hm_pos : 0 < mass (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w))
    (hmass_h_hi : mass (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w) ≤ M₁)
    (hu_le : ‖meanVelocity (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w)‖ ≤
      (M₁ + E₀) / softWeightMassLower M₀ E₀)
    (i j : Fin 3) (hij : i ≠ j)
    (hcov_off : ∫ w : V3,
      (w i - meanVelocity (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w) i) *
      (w j - meanVelocity (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w) j) *
      ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w) = 0)
    (hS_lo : softWeightMassLower M₀ E₀ * covEigLower M₀ M₁ E₀ H₀ (-3 / 2) ≤
      ∫ w : V3,
        (w i - meanVelocity (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w) i) ^ 2 *
        ((1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' w))
    (hpair_dom : Integrable fun p : V3 × V3 =>
      (1 + ‖p.1‖ ^ 2) ^ (γ / 2) * f' p.1 *
        ((1 + ‖p.2‖ ^ 2) ^ (-(3 : ℝ) / 2) * f' p.2) *
        crossComp (p.1 - p.2) (gradient (fun v => Real.log (f' v)) p.1 -
          gradient (fun v => Real.log (f' v)) p.2) i j ^ 2) :
    let ω : V3 → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (γ / 2)
    let η : V3 → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)
    let g' : V3 → V3 := gradient (fun v => Real.log (f' v))
    let mMin : ℝ := softWeightMassLower M₀ E₀
    let sMin : ℝ := mMin * covEigLower M₀ M₁ E₀ H₀ (-3 / 2)
    let uMax : ℝ := (M₁ + E₀) / mMin
    let cLin : ℝ := 3 * (1 + uMax) * (M₁ + E₀)
    let cQuad : ℝ := 3 * (2 + 2 * uMax ^ 2) * (M₁ + E₀)
    let Bmax : ℝ := 2 * cLin + M₁
    let Amax : ℝ := Bmax * uMax + 2 * cQuad
    Integrable (fun v : V3 => ω v * f' v * g' v j ^ 2) ∧
      (2⁻¹ * sMin) * (∫ v : V3, ω v * f' v * g' v j ^ 2) -
          2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin ≤
        ∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := by
  intro ω η g' mMin sMin uMax cLin cQuad Bmax Amax
  have hmMin_pos : 0 < mMin := softWeightMassLower_pos hM₀
  have hsMin_pos : 0 < sMin := mul_pos hmMin_pos (covEigLower_pos hM₀ hM₁)
  have hη_le_one : ∀ w : V3, η w ≤ 1 := fun w =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [sq_nonneg ‖w‖]) (by norm_num)
  have hω_le_one : ∀ v : V3, ω v ≤ 1 := fun v =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [sq_nonneg ‖v‖]) (by linarith only [hγ_hi])
  let h' : V3 → ℝ := fun w => η w * f' w
  let u : V3 := meanVelocity h'
  let S : ℝ := ∫ w : V3, (w i - u i) ^ 2 * h' w
  have hS_pos : 0 < S := lt_of_lt_of_le hsMin_pos hS_lo
  have hraw := weighted_cross_comp_sq_lb (ω := ω) (η := η) hf'_c1 hf'_pos
    (fun v => Real.rpow_pos_of_pos (by positivity) _)
    (fun w => Real.rpow_pos_of_pos (by positivity) _)
    (contDiff_one_add_norm_sq_rpow (γ / 2))
    (contDiff_one_add_norm_sq_rpow (-(3 : ℝ) / 2))
    hf'_int hE' i j hij hm_pos hcov_off (lt_of_lt_of_le hsMin_pos hS_lo)
    hω_le_one hη_le_one
    ⟨3, by norm_num, abs_partial_eta_le⟩
    hpair_dom
  let c0 : ℝ := ∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single j 1) * f' w
  let c1 : ℝ := ∫ w : V3, (w i - u i) ^ 2 * fderiv ℝ η w (EuclideanSpace.single j 1) * f' w
  let c2 : ℝ := ∫ w : V3, (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f' w
  let c3 : ℝ := ∫ w : V3, (w j - u j) * (w i - u i) * fderiv ℝ η w (EuclideanSpace.single i 1) * f' w
  have hu_coord : ∀ k : Fin 3, |u k| ≤ uMax := fun k =>
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k : |u k| ≤ ‖u‖).trans hu_le
  have hsub_bd : ∀ (w : V3) (k : Fin 3), |w k - u k| ≤ ‖w‖ + uMax := fun w k =>
    (abs_sub _ _).trans (add_le_add
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k) (hu_coord k))
  have hclin : ∀ (k l : Fin 3),
      |∫ w : V3, (w k - u k) * fderiv ℝ η w (EuclideanSpace.single l 1) * f' w| ≤ cLin := by
    intro k l
    calc _ ≤ ∫ w : V3, ‖(w k - u k) * fderiv ℝ η w (EuclideanSpace.single l 1) * f' w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : V3, 3 * (1 + uMax) * (f' w + ‖w‖ ^ 2 * f' w) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hf'_int.add hE').const_mul _) (ae_of_all _ fun w => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf'_pos w)]
          have h1 : |w k - u k| ≤ ‖w‖ + uMax := hsub_bd w k
          have hu_nn : 0 ≤ uMax := div_nonneg (by linarith only [hM₁, hE₀]) hmMin_pos.le
          have hk : |w k - u k| ≤ (1 + uMax) * (1 + ‖w‖ ^ 2) := by
            have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
            have s1 : 0 ≤ (‖w‖ - 1) ^ 2 := sq_nonneg _
            have s2 : 0 ≤ uMax * ‖w‖ ^ 2 := mul_nonneg hu_nn (sq_nonneg _)
            linarith only [h1, s1, s2, hw_nn]
          calc |w k - u k| * |fderiv ℝ η w (EuclideanSpace.single l 1)| * f' w
              ≤ ((1 + uMax) * (1 + ‖w‖ ^ 2)) * 3 * f' w :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hk (abs_partial_eta_le w l) (abs_nonneg _)
                    (mul_nonneg (by linarith only [hu_nn]) (by positivity)))
                  (hf'_pos w).le
            _ = 3 * (1 + uMax) * (f' w + ‖w‖ ^ 2 * f' w) := by ring
      _ = 3 * (1 + uMax) * (mass f' + energy f') := by
          unfold mass energy
          rw [integral_const_mul, integral_add hf'_int hE']
      _ ≤ cLin := by
          simp only [cLin]
          have hu_nn : 0 ≤ uMax := div_nonneg (by linarith only [hM₁, hE₀]) hmMin_pos.le
          exact mul_le_mul_of_nonneg_left (add_le_add hmass_f' hE_f') (by linarith only [hu_nn])
  have hcquad : ∀ (k1 k2 l : Fin 3),
      |∫ w : V3, (w k1 - u k1) * (w k2 - u k2) *
        fderiv ℝ η w (EuclideanSpace.single l 1) * f' w| ≤ cQuad := by
    intro k1 k2 l
    calc _ ≤ ∫ w : V3, ‖(w k1 - u k1) * (w k2 - u k2) *
            fderiv ℝ η w (EuclideanSpace.single l 1) * f' w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : V3, 3 * (2 + 2 * uMax ^ 2) * (f' w + ‖w‖ ^ 2 * f' w) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hf'_int.add hE').const_mul _) (ae_of_all _ fun w => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hf'_pos w)]
          have h1 := hsub_bd w k1
          have h2 := hsub_bd w k2
          have hu_nn : 0 ≤ uMax := div_nonneg (by linarith only [hM₁, hE₀]) hmMin_pos.le
          have hsq : (‖w‖ + uMax) ^ 2 ≤ (2 + 2 * uMax ^ 2) * (1 + ‖w‖ ^ 2) := by
            have s1 : 0 ≤ (‖w‖ - uMax) ^ 2 := sq_nonneg _
            have s2 : 0 ≤ uMax ^ 2 * ‖w‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
            have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
            have hu2 : 0 ≤ uMax ^ 2 := sq_nonneg _
            linarith only [s1, s2, hw2, hu2]
          calc |w k1 - u k1| * |w k2 - u k2| * |fderiv ℝ η w (EuclideanSpace.single l 1)| * f' w
              ≤ (‖w‖ + uMax) ^ 2 * 3 * f' w :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (by rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                    (abs_partial_eta_le w l) (abs_nonneg _) (sq_nonneg _))
                  (hf'_pos w).le
            _ ≤ (2 + 2 * uMax ^ 2) * (1 + ‖w‖ ^ 2) * 3 * f' w :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hsq (by norm_num)) (hf'_pos w).le
            _ = 3 * (2 + 2 * uMax ^ 2) * (f' w + ‖w‖ ^ 2 * f' w) := by ring
      _ = 3 * (2 + 2 * uMax ^ 2) * (mass f' + energy f') := by
          unfold mass energy
          rw [integral_const_mul, integral_add hf'_int hE']
      _ ≤ cQuad := by
          simp only [cQuad]
          exact mul_le_mul_of_nonneg_left (add_le_add hmass_f' hE_f') (by positivity)
  have hc0 : |c0| ≤ cLin := hclin i j
  have hc2 : |c2| ≤ cLin := hclin i i
  have hc1 : |c1| ≤ cQuad := by
    have heq : c1 = ∫ w : V3, (w i - u i) * (w i - u i) *
        fderiv ℝ η w (EuclideanSpace.single j 1) * f' w :=
      integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [heq]
    exact hcquad i i j
  have hc3 : |c3| ≤ cQuad := hcquad j i i
  have hR_int_le : ∫ v : V3, ω v * f' v *
      ((v i - u i) * c0 - c1 - mass h' * (v j - u j) - (v j - u j) * c2 + c3) ^ 2 ≤
      2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) := by
    calc _ ≤ ∫ v : V3, 2 * (Amax ^ 2 + Bmax ^ 2) * (f' v + ‖v‖ ^ 2 * f' v) := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun v => mul_nonneg
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf'_pos v).le) (sq_nonneg _))
            ((hf'_int.add hE').const_mul _) (ae_of_all _ fun v => ?_)
          have hvi := hsub_bd v i
          have hvj := hsub_bd v j
          have hRabs : |(v i - u i) * c0 - c1 - mass h' * (v j - u j) -
              (v j - u j) * c2 + c3| ≤ Amax + Bmax * ‖v‖ := by
            calc _ ≤ |(v i - u i) * c0| + |c1| + |mass h' * (v j - u j)| +
                  |(v j - u j) * c2| + |c3| := by
                  linarith only [
                    abs_add_le ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
                      (v j - u j) * c2) c3,
                    abs_sub ((v i - u i) * c0 - c1 - mass h' * (v j - u j)) ((v j - u j) * c2),
                    abs_sub ((v i - u i) * c0 - c1) (mass h' * (v j - u j)),
                    abs_sub ((v i - u i) * c0) c1]
              _ = |v i - u i| * |c0| + |c1| + mass h' * |v j - u j| +
                  |v j - u j| * |c2| + |c3| := by
                  rw [abs_mul (v i - u i) c0, abs_mul (mass h') (v j - u j),
                    abs_mul (v j - u j) c2, abs_of_pos hm_pos]
              _ ≤ (‖v‖ + uMax) * cLin + cQuad + M₁ * (‖v‖ + uMax) +
                  (‖v‖ + uMax) * cLin + cQuad := by gcongr
              _ = Amax + Bmax * ‖v‖ := by simp only [Amax, Bmax]; ring
          have hRsq : ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
              (v j - u j) * c2 + c3) ^ 2 ≤ 2 * (Amax ^ 2 + Bmax ^ 2) * (1 + ‖v‖ ^ 2) := by
            have hsq1 : ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
                (v j - u j) * c2 + c3) ^ 2 ≤ (Amax + Bmax * ‖v‖) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hRabs 2
            have hs1 : 0 ≤ (Amax - Bmax * ‖v‖) ^ 2 := sq_nonneg _
            have hm' : (Bmax * ‖v‖) ^ 2 = Bmax ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
            have hs2 : 0 ≤ Amax ^ 2 * ‖v‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
            have hs3 : 0 ≤ Bmax ^ 2 := sq_nonneg _
            linarith only [hsq1, hs1, hm', hs2, hs3]
          calc ω v * f' v * ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
                (v j - u j) * c2 + c3) ^ 2
              ≤ 1 * f' v * ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
                (v j - u j) * c2 + c3) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hω_le_one v) (hf'_pos v).le) (sq_nonneg _)
            _ = f' v * ((v i - u i) * c0 - c1 - mass h' * (v j - u j) -
                (v j - u j) * c2 + c3) ^ 2 := by ring
            _ ≤ f' v * (2 * (Amax ^ 2 + Bmax ^ 2) * (1 + ‖v‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hRsq (hf'_pos v).le
            _ = 2 * (Amax ^ 2 + Bmax ^ 2) * (f' v + ‖v‖ ^ 2 * f' v) := by
                have hre : ∀ x y z : ℝ, x * (2 * y * (1 + z)) = 2 * y * (x + z * x) :=
                  fun _ _ _ => by ring
                exact hre _ _ _
      _ = 2 * (Amax ^ 2 + Bmax ^ 2) * (mass f' + energy f') := by
          unfold mass energy
          rw [integral_const_mul, integral_add hf'_int hE']
      _ ≤ 2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hmass_f' hE_f') (by positivity)
  have hS_lo' : sMin ≤ S := hS_lo
  have hterm1 : (2⁻¹ * sMin) * (∫ v : V3, ω v * f' v * g' v j ^ 2) ≤
      (2⁻¹ * S) * (∫ v : V3, ω v * f' v * g' v j ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hS_lo'])
      (integral_nonneg fun v => mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf'_pos v).le) (sq_nonneg _))
  have hterm2 : S⁻¹ * (∫ v : V3, ω v * f' v *
      ((v i - u i) * c0 - c1 - mass h' * (v j - u j) - (v j - u j) * c2 + c3) ^ 2) ≤
      2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hsMin_pos hS_lo') hR_int_le
      (integral_nonneg fun v => mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf'_pos v).le) (sq_nonneg _))
      (by positivity)
  have hraw' : (2⁻¹ * S) * (∫ v : V3, ω v * f' v * g' v j ^ 2) -
      S⁻¹ * (∫ v : V3, ω v * f' v *
        ((v i - u i) * c0 - c1 - mass h' * (v j - u j) - (v j - u j) * c2 + c3) ^ 2) ≤
      ∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := hraw.2
  exact ⟨hraw.1, by linarith only [hterm1, hterm2, hraw']⟩

/-- **Desvillettes–Villani / Desvillettes coercive weighted Fisher-information lower bound for
soft and Coulomb potentials (`γ ∈ [-3, 0]`, including true Coulomb `γ = -3`).** Proves both
finiteness of the weighted Fisher information integrand and the explicit lower bound. -/
theorem dv_fisher_coercivity_soft_coulomb {γ : ℝ} (hγ_lo : -3 ≤ γ) (hγ_hi : γ ≤ 0)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hH : Integrable fun v : V3 => f v * Real.log (f v))
    (hdiss : Integrable (landauDissipationDensity γ f))
    {M₀ M₁ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hM_hi : mass f ≤ M₁) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀) :
    Integrable (fun v : V3 => (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v)) ∧
      softCoercivityC1 M₀ M₁ E₀ H₀ γ * weightedFisherInfo γ f -
          softCoercivityC2 M₀ M₁ E₀ H₀ γ ≤
        landauEntropyDissipation γ f := by
  let ω : V3 → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (γ / 2)
  let η : V3 → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-(3 : ℝ) / 2)
  let h : V3 → ℝ := fun w => η w * f w
  have hm_lo : softWeightMassLower M₀ E₀ ≤ mass h :=
    mass_eta_lower (fun w => (hpos w).le) hf_int hE hM₀ hE₀ hM_le hE_le
  have hm_pos : 0 < mass h := lt_of_lt_of_le (softWeightMassLower_pos hM₀) hm_lo
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hpos w).le
  have hη_le_one : ∀ w, η w ≤ 1 := fun w =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖w‖]) (by norm_num)
  have hh_int : Integrable h := hf_int.mono'
    ((contDiff_one_add_norm_sq_rpow _).continuous.aestronglyMeasurable.mul
      hf.continuous.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hh0 w)]; exact mul_le_of_le_one_left (hpos w).le (hη_le_one w))
  have hhE : Integrable fun w : V3 => ‖w‖ ^ 2 * h w := hE.mono'
    (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hpos w).le (hη_le_one w)) (sq_nonneg _))
  -- Rotate into the eigenbasis of covMatrix h
  let hHmat := covMatrix_isHermitian h
  let O : V3 ≃ₗᵢ[ℝ] V3 := hHmat.eigenvectorBasis.repr.symm
  let eO : V3 ≃ᵐ V3 := O.toHomeomorph.toMeasurableEquiv
  let eOO : V3 × V3 ≃ᵐ V3 × V3 := eO.prodCongr eO
  have hO : MeasurePreserving eO volume volume := O.measurePreserving
  have hOO : MeasurePreserving eOO volume volume := hO.prod hO
  let f' : V3 → ℝ := fun v => f (O v)
  let h' : V3 → ℝ := fun w => h (O w)
  have hf'_c1 : ContDiff ℝ 1 f' := hf.comp O.toContinuousLinearMap.contDiff
  have hf'_pos : ∀ v, 0 < f' v := fun v => hpos (O v)
  have hh'_eq : h' = fun w => η w * f' w := by
    ext w; simp [h', h, f', η, O.norm_map]
  have hf'_int : Integrable f' :=
    (hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hf_int
  have hE' : Integrable fun v : V3 => ‖v‖ ^ 2 * f' v := by
    have := (hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hE
    exact this.congr (ae_of_all _ fun v => by
      change ‖O v‖ ^ 2 * f (O v) = ‖v‖ ^ 2 * f (O v)
      rw [O.norm_map])
  have hW_eq : weightedFisherInfo γ f' = weightedFisherInfo γ f := by
    unfold weightedFisherInfo
    rw [← hO.integral_comp'
      (g := fun v => (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient (fun z => f (O z)) v‖ ^ 2 / f (O v)) =
      (1 + ‖O v‖ ^ 2) ^ (γ / 2) * (‖gradient f (O v)‖ ^ 2 / f (O v))
    rw [gradient_comp_linearIsometryEquiv, O.symm.norm_map, O.norm_map]
  have hD_eq : landauEntropyDissipation γ f' = landauEntropyDissipation γ f := by
    unfold landauEntropyDissipation
    congr 1
    rw [← hOO.integral_comp' (g := landauDissipationDensity γ f)]
    exact integral_congr_ae (ae_of_all _ fun p =>
      landauDissipationDensity_comp_linearIsometryEquiv γ O f p)
  have hmass_f' : mass f' = mass f := hO.integral_comp' (g := f)
  have hE_f' : energy f' = energy f := by
    unfold energy
    rw [← hO.integral_comp' (g := fun v => ‖v‖ ^ 2 * f v)]
    exact integral_congr_ae (ae_of_all _ fun v => by
      change ‖v‖ ^ 2 * f (O v) = ‖O v‖ ^ 2 * f (O v)
      rw [O.norm_map])
  have hmass_h' : mass h' = mass h := hO.integral_comp' (g := h)
  have hmass_h_hi : mass h ≤ M₁ :=
    (integral_mono hh_int hf_int fun w => mul_le_of_le_one_left (hpos w).le (hη_le_one w)).trans hM_hi
  have hD'_int : Integrable (landauDissipationDensity γ f') := by
    have hcomp := (hOO.integrable_comp_emb
      (O.toHomeomorph.prodCongr O.toHomeomorph).measurableEmbedding).2 hdiss
    exact hcomp.congr (ae_of_all _ fun p =>
      (landauDissipationDensity_comp_linearIsometryEquiv γ O f p).symm)
  -- Pointwise domination of each cross component by landauDissipationDensity
  let g' : V3 → V3 := gradient (fun v => Real.log (f' v))
  have hpair_dom : ∀ (i j : Fin 3),
      Integrable fun p : V3 × V3 =>
        ω p.1 * f' p.1 * (η p.2 * f' p.2) * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := by
    intro i j
    refine (hD'_int.const_mul ((2 : ℝ) ^ (-(γ / 2)))).mono' ?_ ?_
    · have hgc := continuous_gradient_log hf'_c1 hf'_pos
      have hωc := (contDiff_one_add_norm_sq_rpow (γ / 2)).continuous
      have hηc := (contDiff_one_add_norm_sq_rpow (-(3 : ℝ) / 2)).continuous
      exact ((((hωc.comp continuous_fst).mul (hf'_c1.continuous.comp continuous_fst)).mul
        ((hηc.comp continuous_snd).mul (hf'_c1.continuous.comp continuous_snd))).mul
        ((continuous_crossComp_of_continuous hgc i j).pow 2)).aestronglyMeasurable
    · filter_upwards [ae_ne_prod] with p hne
      rw [Real.norm_of_nonneg (by
        have h1 : 0 ≤ ω p.1 := Real.rpow_nonneg (by positivity) _
        have h2 : 0 ≤ η p.2 := Real.rpow_nonneg (by positivity) _
        have h3 := (hf'_pos p.1).le
        have h4 := (hf'_pos p.2).le
        positivity)]
      have hη_le_ω : η p.2 ≤ ω p.2 := Real.rpow_le_rpow_of_exponent_le
        (by linarith [sq_nonneg ‖p.2‖]) (by linarith)
      have hpow := norm_sub_rpow_ge_product hγ_hi hne
      have hcross_le : crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 ≤
          ‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 - ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2 := by
        rw [norm_sq_mul_sub_inner_sq_eq_sum_lt]
        exact crossComp_sq_le_sum_lt (p.1 - p.2) (g' p.1 - g' p.2) i j
      have hd_eq : landauDissipationDensity γ f' p =
          ‖p.1 - p.2‖ ^ γ * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
            ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) * (f' p.1 * f' p.2) := by
        unfold landauDissipationDensity; rw [landauQuadForm_eq_norm]
      rw [hd_eq]
      have h2cancel : (2 : ℝ) ^ (-(γ / 2)) * (2 : ℝ) ^ (γ / 2) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      have hprod_le : ω p.1 * η p.2 ≤ (2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ := by
        calc ω p.1 * η p.2 ≤ ω p.1 * ω p.2 := mul_le_mul_of_nonneg_left hη_le_ω
              (Real.rpow_nonneg (by positivity) _)
          _ = (2 : ℝ) ^ (-(γ / 2)) * ((2 : ℝ) ^ (γ / 2) * ω p.1 * ω p.2) := by
              rw [← mul_assoc, ← mul_assoc, h2cancel, one_mul]
          _ ≤ (2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg two_pos.le _)
      calc ω p.1 * f' p.1 * (η p.2 * f' p.2) * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2
          = (ω p.1 * η p.2) * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 * (f' p.1 * f' p.2) := by
            ring
        _ ≤ ((2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ) *
              (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 - ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) *
              (f' p.1 * f' p.2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hprod_le hcross_le (sq_nonneg _)
                (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (norm_nonneg _) γ)))
              (mul_pos (hf'_pos p.1) (hf'_pos p.2)).le
        _ = (2 : ℝ) ^ (-(γ / 2)) * (‖p.1 - p.2‖ ^ γ *
              (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 - ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) *
              (f' p.1 * f' p.2)) := by ring
  -- Bound the uniform constants
  set mMin := softWeightMassLower M₀ E₀
  set sMin := mMin * covEigLower M₀ M₁ E₀ H₀ (-(3 : ℝ) / 2)
  set uMax := (M₁ + E₀) / mMin
  set cLin := 3 * (1 + uMax) * (M₁ + E₀)
  set cQuad := 3 * (2 + 2 * uMax ^ 2) * (M₁ + E₀)
  set Bmax := 2 * cLin + M₁
  set Amax := Bmax * uMax + 2 * cQuad
  have hmMin_pos : 0 < mMin := softWeightMassLower_pos hM₀
  have hsMin_pos : 0 < sMin := mul_pos hmMin_pos (covEigLower_pos hM₀ hM₁)
  have hu_le : ‖meanVelocity h'‖ ≤ uMax := by
    unfold meanVelocity
    rw [hmass_h', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le)]
    have hsm_le : ‖∫ w : V3, h' w • w‖ ≤ M₁ + E₀ := by
      calc ‖∫ w : V3, h' w • w‖
          ≤ ∫ w : V3, ‖h' w • w‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w : V3, (f' w + ‖w‖ ^ 2 * f' w) := by
            refine integral_mono ?_ (hf'_int.add hE') fun w => ?_
            · have hh'_int : Integrable h' :=
                (hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hh_int
              have hh'E : Integrable fun w : V3 => ‖w‖ ^ 2 * h' w :=
                ((hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hhE).congr
                  (ae_of_all _ fun w => by
                    change ‖O w‖ ^ 2 * h (O w) = ‖w‖ ^ 2 * h (O w)
                    rw [O.norm_map])
              exact (integrable_smul_id_mul (fun w => hh0 (O w)) hh'_int hh'E).norm
            · change ‖h' w • w‖ ≤ f' w + ‖w‖ ^ 2 * f' w
              rw [norm_smul, Real.norm_of_nonneg (hh0 (O w))]
              change h' w * ‖w‖ ≤ f' w + ‖w‖ ^ 2 * f' w
              rw [hh'_eq]
              dsimp only
              have h1 : η w * f' w ≤ f' w := mul_le_of_le_one_left (hf'_pos w).le (hη_le_one w)
              have h2 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
              exact (mul_le_mul h1 h2 (norm_nonneg w) (hf'_pos w).le).trans_eq (by ring)
        _ = mass f' + energy f' := integral_add hf'_int hE'
        _ ≤ M₁ + E₀ := by rw [hmass_f', hE_f']; linarith
    calc (mass h)⁻¹ * ‖∫ w : V3, h' w • w‖ ≤ mMin⁻¹ * (M₁ + E₀) := by
          gcongr
      _ = uMax := by simp [uMax, div_eq_inv_mul]
  -- Apply weighted_cross_comp_sq_lb to every ordered pair i ≠ j
  have hpair_lb : ∀ (i j : Fin 3), i ≠ j →
      Integrable (fun v : V3 => ω v * f' v * g' v j ^ 2) ∧
        (2⁻¹ * sMin) * (∫ v : V3, ω v * f' v * g' v j ^ 2) -
            2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin ≤
          ∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
            crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := by
    intro i j hij
    have hh'_eq' : (fun w : V3 => η w * f' w) = h' := hh'_eq.symm
    have hcov_off : ∫ w : V3,
        (w i - meanVelocity (fun w : V3 => η w * f' w) i) *
        (w j - meanVelocity (fun w : V3 => η w * f' w) j) * (η w * f' w) = 0 := by
      have h0 := covMatrix_comp_eigenvectorBasis h hh0 hh_int hhE hm_pos i j hij
      change ∫ w : V3, (w i - meanVelocity h' i) * (w j - meanVelocity h' j) * h' w = 0 at h0
      rw [show (fun w : V3 => η w * f' w) = h' from hh'_eq.symm]
      refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans h0
      rw [congrFun hh'_eq.symm w]
    have hdiag := covMatrix_diag_comp_eigenvectorBasis h hh0 hh_int hhE hm_pos i
    have heig := covMatrix_eigenvalue_ge (α := -(3 : ℝ) / 2) (by norm_num)
      (fun w => (hpos w).le) hf_int hE hH hM₀ hM₁ hE₀ hM_le hM_hi hE_le hH_le hm_pos i
    have hS_lo : sMin ≤ ∫ w : V3,
        (w i - meanVelocity (fun w : V3 => η w * f' w) i) ^ 2 * (η w * f' w) := by
      have hdeq : ∫ w : V3,
          (w i - meanVelocity (fun w : V3 => η w * f' w) i) ^ 2 * (η w * f' w) =
          mass h * hHmat.eigenvalues i := by
        rw [show (fun w : V3 => η w * f' w) = h' from hh'_eq.symm]
        refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans hdiag
        rw [congrFun hh'_eq.symm w]
      rw [hdeq]
      exact mul_le_mul hm_lo heig (covEigLower_pos hM₀ hM₁).le hm_pos.le
    have hu_le' : ‖meanVelocity (fun w : V3 => η w * f' w)‖ ≤ uMax := by
      rw [hh'_eq']; exact hu_le
    exact soft_coulomb_pair_lb hγ_hi hf'_c1 hf'_pos hf'_int hE' hM₀ hM₁ hE₀
      (hmass_f' ▸ hM_hi) (hE_f' ▸ hE_le) (by rwa [← hh'_eq, hmass_h'])
      (by rwa [← hh'_eq, hmass_h'])
      hu_le' i j hij hcov_off hS_lo (hpair_dom i j)
  -- Sum over all 6 ordered pairs (i, j) with i ≠ j
  have h01 := (hpair_lb 0 1 (by decide)).2
  have h02 := (hpair_lb 0 2 (by decide)).2
  have h10 := (hpair_lb 1 0 (by decide)).2
  have h12 := (hpair_lb 1 2 (by decide)).2
  have h20 := (hpair_lb 2 0 (by decide)).2
  have h21 := (hpair_lb 2 1 (by decide)).2
  have hci : ∀ j : Fin 3, Integrable fun v : V3 => ω v * f' v * g' v j ^ 2 := fun j =>
    match j with
    | 0 => (hpair_lb 1 0 (by decide)).1
    | 1 => (hpair_lb 0 1 (by decide)).1
    | 2 => (hpair_lb 0 2 (by decide)).1
  have hI'_eq : ∀ v : V3,
      ω v * f' v * g' v 0 ^ 2 + ω v * f' v * g' v 1 ^ 2 + ω v * f' v * g' v 2 ^ 2 =
        ω v * (‖gradient f' v‖ ^ 2 / f' v) := fun v => by
    have hsum : g' v 0 ^ 2 + g' v 1 ^ 2 + g' v 2 ^ 2 = ‖g' v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [show ω v * f' v * g' v 0 ^ 2 + ω v * f' v * g' v 1 ^ 2 + ω v * f' v * g' v 2 ^ 2 =
        ω v * (f' v * (g' v 0 ^ 2 + g' v 1 ^ 2 + g' v 2 ^ 2)) by ring, hsum,
      ← norm_sq_gradient_div_eq_mul_log (hf'_c1.differentiable one_ne_zero v) (hf'_pos v)]
  have hI' : Integrable fun v : V3 => ω v * (‖gradient f' v‖ ^ 2 / f' v) :=
    (((hci 0).add (hci 1)).add (hci 2)).congr (ae_of_all _ hI'_eq)
  have hI : Integrable fun v : V3 => (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v) := by
    have hO_symm : MeasurePreserving eO.symm volume volume := O.symm.measurePreserving
    have hcomp := (hO_symm.integrable_comp_emb O.symm.toHomeomorph.measurableEmbedding).2 hI'
    refine hcomp.congr (ae_of_all _ fun v => ?_)
    change (1 + ‖O.symm v‖ ^ 2) ^ (γ / 2) *
        (‖gradient (fun z => f (O z)) (O.symm v)‖ ^ 2 / f (O (O.symm v))) =
      (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v)
    rw [gradient_comp_linearIsometryEquiv, O.symm.norm_map, O.symm.norm_map, O.apply_symm_apply]
  have hfish_sum : (∫ v : V3, ω v * f' v * g' v 0 ^ 2) +
      (∫ v : V3, ω v * f' v * g' v 1 ^ 2) +
      (∫ v : V3, ω v * f' v * g' v 2 ^ 2) = weightedFisherInfo γ f' := by
    rw [← integral_add (f := fun v : V3 => ω v * f' v * g' v 0 ^ 2)
        (g := fun v : V3 => ω v * f' v * g' v 1 ^ 2) (hci 0) (hci 1),
      ← integral_add (f := fun v : V3 => ω v * f' v * g' v 0 ^ 2 + ω v * f' v * g' v 1 ^ 2)
        (g := fun v : V3 => ω v * f' v * g' v 2 ^ 2) ((hci 0).add (hci 1)) (hci 2)]
    exact integral_congr_ae (ae_of_all _ hI'_eq)
  have hsum_dom : (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 1 ^ 2) +
      (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 2 ^ 2) +
      (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 0 ^ 2) +
      (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 2 ^ 2) +
      (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 0 ^ 2) +
      (∫ p : V3 × V3, ω p.1 * f' p.1 * (η p.2 * f' p.2) *
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 1 ^ 2) ≤
      2 * (2 : ℝ) ^ (-(γ / 2)) * ∫ p : V3 × V3, landauDissipationDensity γ f' p := by
    let P : Fin 3 → Fin 3 → V3 × V3 → ℝ := fun i j p =>
      ω p.1 * f' p.1 * (η p.2 * f' p.2) * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2
    change (∫ p, P 0 1 p) + (∫ p, P 0 2 p) + (∫ p, P 1 0 p) +
        (∫ p, P 1 2 p) + (∫ p, P 2 0 p) + (∫ p, P 2 1 p) ≤ _
    rw [← integral_add (f := P 0 1) (g := P 0 2) (hpair_dom 0 1) (hpair_dom 0 2),
      ← integral_add (f := fun p => P 0 1 p + P 0 2 p) (g := P 1 0)
        ((hpair_dom 0 1).add (hpair_dom 0 2)) (hpair_dom 1 0),
      ← integral_add (f := fun p => P 0 1 p + P 0 2 p + P 1 0 p) (g := P 1 2)
        (((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)) (hpair_dom 1 2),
      ← integral_add (f := fun p => P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p) (g := P 2 0)
        ((((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)).add (hpair_dom 1 2))
        (hpair_dom 2 0),
      ← integral_add (f := fun p => P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p + P 2 0 p) (g := P 2 1)
        (((((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)).add (hpair_dom 1 2)).add
          (hpair_dom 2 0)) (hpair_dom 2 1),
      ← integral_const_mul]
    refine integral_mono_ae
      ((((((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)).add (hpair_dom 1 2)).add (hpair_dom 2 0)).add (hpair_dom 2 1))
      (hD'_int.const_mul _) ?_
    filter_upwards [ae_ne_prod] with p hne
    have hη_le_ω : η p.2 ≤ ω p.2 := Real.rpow_le_rpow_of_exponent_le
      (by linarith [sq_nonneg ‖p.2‖]) (by linarith)
    have hpow := norm_sub_rpow_ge_product hγ_hi hne
    have h2cancel : (2 : ℝ) ^ (-(γ / 2)) * (2 : ℝ) ^ (γ / 2) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have hprod_le : ω p.1 * η p.2 ≤ (2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ := by
      calc ω p.1 * η p.2 ≤ ω p.1 * ω p.2 := mul_le_mul_of_nonneg_left hη_le_ω
            (Real.rpow_nonneg (by positivity) _)
        _ = (2 : ℝ) ^ (-(γ / 2)) * ((2 : ℝ) ^ (γ / 2) * ω p.1 * ω p.2) := by
            rw [← mul_assoc, ← mul_assoc, h2cancel, one_mul]
        _ ≤ (2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg two_pos.le _)
    have hcsum : crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 1 ^ 2 +
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 2 ^ 2 +
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 0 ^ 2 +
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 2 ^ 2 +
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 0 ^ 2 +
        crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 1 ^ 2 =
        2 * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 - ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) := by
      rw [norm_sq_mul_sub_inner_sq_eq_sum_lt]
      simp only [crossComp]
      ring
    have hd_eq : landauDissipationDensity γ f' p =
        ‖p.1 - p.2‖ ^ γ * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
          ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) * (f' p.1 * f' p.2) := by
      unfold landauDissipationDensity; rw [landauQuadForm_eq_norm]
    have hfactor : ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 1 ^ 2 +
        ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 2 ^ 2 +
        ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 0 ^ 2 +
        ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 2 ^ 2 +
        ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 0 ^ 2 +
        ω p.1 * f' p.1 * (η p.2 * f' p.2) *
          crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 1 ^ 2 =
        (ω p.1 * η p.2) * (2 * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
          ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2)) * (f' p.1 * f' p.2) := by
      rw [← hcsum]; ring
    rw [hfactor, hd_eq]
    calc (ω p.1 * η p.2) * (2 * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
            ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2)) * (f' p.1 * f' p.2)
        ≤ ((2 : ℝ) ^ (-(γ / 2)) * ‖p.1 - p.2‖ ^ γ) *
            (2 * (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
              ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2)) * (f' p.1 * f' p.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprod_le
              (mul_nonneg (by norm_num) (norm_sq_mul_sub_inner_sq_nonneg _ _)))
            (mul_pos (hf'_pos p.1) (hf'_pos p.2)).le
      _ = 2 * (2 : ℝ) ^ (-(γ / 2)) * (‖p.1 - p.2‖ ^ γ *
            (‖p.1 - p.2‖ ^ 2 * ‖g' p.1 - g' p.2‖ ^ 2 -
              ⟪p.1 - p.2, g' p.1 - g' p.2⟫ ^ 2) * (f' p.1 * f' p.2)) := by ring
  have hcomb : sMin * weightedFisherInfo γ f' -
      12 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin ≤
      2 * (2 : ℝ) ^ (-(γ / 2)) * ∫ p : V3 × V3, landauDissipationDensity γ f' p := by
    have h6 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h01 h02) h10) h12) h20) h21
    have hlhs : 2 * (2⁻¹ * sMin) * ((∫ v : V3, ω v * f' v * g' v 0 ^ 2) +
          (∫ v : V3, ω v * f' v * g' v 1 ^ 2) + (∫ v : V3, ω v * f' v * g' v 2 ^ 2)) -
        6 * (2 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin) =
        sMin * weightedFisherInfo γ f' - 12 * (Amax ^ 2 + Bmax ^ 2) * (M₁ + E₀) / sMin := by
      rw [hfish_sum]; ring
    linarith only [h6, hsum_dom, hlhs]
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg two_pos.le (γ / 2 - 2))
  have hcoef_rhs : (2 : ℝ) ^ (γ / 2 - 2) * (2 * (2 : ℝ) ^ (-(γ / 2))) = 2⁻¹ := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(γ / 2)) = (2 : ℝ) ^ (1 + -(γ / 2)) by
        rw [Real.rpow_add two_pos, Real.rpow_one],
      ← Real.rpow_add two_pos, show γ / 2 - 2 + (1 + -(γ / 2)) = -1 by ring]
    norm_num
  rw [show (2 : ℝ) ^ (γ / 2 - 2) * (2 * (2 : ℝ) ^ (-(γ / 2)) *
        ∫ p : V3 × V3, landauDissipationDensity γ f' p) =
      2⁻¹ * ∫ p : V3 × V3, landauDissipationDensity γ f' p by
        rw [← mul_assoc, hcoef_rhs], mul_sub] at hmul
  rw [← hW_eq, ← hD_eq]
  refine ⟨hI, ?_⟩
  unfold landauEntropyDissipation softCoercivityC1 softCoercivityC2
  dsimp only [mMin, sMin, uMax, cLin, cQuad, Bmax, Amax] at hmul ⊢
  linarith only [hmul]

/-! ### Hard potentials (`γ ∈ [0, 1]`) -/

/-- Exact divergence-form expansion of the Landau entropy dissipation for hard potentials `γ ≥ 0`:
`D_L^γ(f) = ∫ f(v) (∇ log f(v))ᵀ (a^γ * f)(v) (∇ log f(v)) dv - 2 (γ + 3) ∬ ‖v - w‖^γ f(v) f(w) dv dw`. -/
theorem landau_dissipation_eq_convolved_sub_drift {γ : ℝ} (hγ : 0 ≤ γ)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hdiag : Integrable fun p : V3 × V3 =>
      f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (gradient (fun v => Real.log (f v)) p.1))
    (hcross : Integrable fun p : V3 × V3 =>
      f p.1 * f p.2 * ⟪gradient (fun v => Real.log (f v)) p.1,
        landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (f v)) p.2)⟫)
    (hprod_a : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 => landauMatrix γ (v - w) i j * f w)
    (hda_f : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 =>
        fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w) (EuclideanSpace.single j 1) * f w)
    (hprod_b : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 => landauDrift γ (v - w) i * f v)
    (hdb_f : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (v - w) (EuclideanSpace.single i 1) * f v)
    (hcross_entry : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient f p.2 j))
    (hcross_da : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (p.1 - p.2)
          (EuclideanSpace.single j 1) * f p.2))
    (hdrift_entry : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2))
    (hdb_p : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
          (EuclideanSpace.single i 1) * (f p.1 * f p.2)) :
    landauEntropyDissipation γ f =
      (∫ v : V3, f v * convolvedLandauQuadForm γ f v (gradient (fun z => Real.log (f z)) v)) -
        2 * (γ + 3) * ∫ p : V3 × V3, ‖p.1 - p.2‖ ^ γ * (f p.1 * f p.2) := by
  set g : V3 → V3 := gradient (fun z => Real.log (f z))
  let eSwap : V3 × V3 ≃ᵐ V3 × V3 := MeasurableEquiv.prodComm
  have hswap_mp : MeasurePreserving eSwap volume volume := Measure.measurePreserving_swap
  have hsym : Integrable fun p : V3 × V3 =>
      f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.2) := by
    have h := (hswap_mp.integrable_comp_emb eSwap.measurableEmbedding).2 hdiag
    refine h.congr (ae_of_all _ fun p => ?_)
    have hsp : eSwap p = p.swap := rfl
    simp only [Function.comp_apply, hsp, Prod.fst_swap, Prod.snd_swap]
    have hsub : p.2 - p.1 = -(p.1 - p.2) := by abel
    rw [hsub, landauQuadForm_neg_left, mul_comm (f p.2)]
  have hexp : landauDissipationDensity γ f = fun p : V3 × V3 =>
      f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1) +
      f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.2) -
      2 * (f p.1 * f p.2 * ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫) := by
    ext p
    unfold landauDissipationDensity
    rw [landauQuadForm_eq_inner, landauQuadForm_eq_inner, landauQuadForm_eq_inner]
    have hlin : landauMatrixVec γ (p.1 - p.2) (g p.1 - g p.2) =
        landauMatrixVec γ (p.1 - p.2) (g p.1) - landauMatrixVec γ (p.1 - p.2) (g p.2) := by
      simp only [landauMatrixVec_eq, inner_sub_right, smul_sub, sub_smul]
      abel
    have hsym_ip : ⟪g p.2, landauMatrixVec γ (p.1 - p.2) (g p.1)⟫ =
        ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫ := by
      simp only [landauMatrixVec_eq, real_inner_smul_right, inner_sub_right,
        real_inner_comm (g p.2) (g p.1), real_inner_comm (g p.2) (p.1 - p.2),
        real_inner_comm (p.1 - p.2) (g p.1)]
      ring
    rw [hlin, inner_sub_left, inner_sub_right, inner_sub_right, hsym_ip]
    ring
  have hD_split : landauEntropyDissipation γ f =
      (∫ v : V3, f v * convolvedLandauQuadForm γ f v (g v)) -
        ∫ p : V3 × V3, f p.1 * f p.2 * ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫ := by
    unfold landauEntropyDissipation
    rw [hexp, integral_sub
        (f := fun p : V3 × V3 => f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1) +
          f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.2))
        (g := fun p : V3 × V3 => 2 * (f p.1 * f p.2 * ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫))
        (hdiag.add hsym) (hcross.const_mul 2),
      integral_add hdiag hsym, integral_const_mul]
    have heq_s : ∫ p : V3 × V3, f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.2) =
        ∫ p : V3 × V3, f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1) := by
      rw [← hswap_mp.integral_comp'
        (g := fun p : V3 × V3 => f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1))]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hsp : eSwap p = p.swap := rfl
      simp only [hsp, Prod.fst_swap, Prod.snd_swap]
      have hsub : p.2 - p.1 = -(p.1 - p.2) := by abel
      rw [hsub, landauQuadForm_neg_left, mul_comm (f p.2)]
    rw [heq_s]
    have hfirst : ∫ p : V3 × V3, f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1) =
        ∫ v : V3, f v * convolvedLandauQuadForm γ f v (g v) := by
      rw [show (∫ p : V3 × V3, f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (g p.1)) =
        ∫ v : V3, ∫ w : V3, f v * f w * landauQuadForm γ (v - w) (g v) from
        integral_prod _ hdiag]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      unfold convolvedLandauQuadForm
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [hfirst]
    ring
  rw [hD_split]
  congr 1
  -- Evaluate cross term via two applications of integration by parts
  have hfg : ∀ v k, f v * g v k = gradient f v k := fun v k => by
    dsimp only [g]
    rw [gradient_log_eq (hf.differentiable one_ne_zero v) (hpos v).ne',
      PiLp.smul_apply, smul_eq_mul]
    have hne : f v ≠ 0 := (hpos v).ne'
    field_simp
  have hcross_eq : ∫ p : V3 × V3, f p.1 * f p.2 *
      ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ v : V3, gradient f v i * ∫ w : V3, landauMatrix γ (v - w) i j * gradient f w j := by
    have hpw : ∀ p : V3 × V3,
        f p.1 * f p.2 * ⟪g p.1, landauMatrixVec γ (p.1 - p.2) (g p.2)⟫ =
          ∑ i : Fin 3, ∑ j : Fin 3,
            gradient f p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient f p.2 j) := by
      intro p
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm (landauMatrixVec γ (p.1 - p.2) (g p.2) i)]
      change f p.1 * f p.2 * (g p.1 i * ∑ j : Fin 3, landauMatrix γ (p.1 - p.2) i j * g p.2 j) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := hfg p.1 i
      have h2 := hfg p.2 j
      calc f p.1 * f p.2 * (g p.1 i * (landauMatrix γ (p.1 - p.2) i j * g p.2 j))
          = (f p.1 * g p.1 i) * (landauMatrix γ (p.1 - p.2) i j * (f p.2 * g p.2 j)) := by ring
        _ = gradient f p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient f p.2 j) := by rw [h1, h2]
    simp_rw [hpw]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hcross_entry i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hcross_entry i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (∫ p : V3 × V3, gradient f p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient f p.2 j)) =
      ∫ v : V3, ∫ w : V3, gradient f v i * (landauMatrix γ (v - w) i j * gradient f w j) from
      integral_prod _ (hcross_entry i j)]
    refine integral_congr_ae (ae_of_all _ fun v => integral_const_mul _ _)
  rw [hcross_eq]
  have hstep1 : ∀ (i j : Fin 3),
      ∫ v : V3, gradient f v i * ∫ w : V3, landauMatrix γ (v - w) i j * gradient f w j =
        ∫ v : V3, gradient f v i *
          ∫ w : V3, fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
            (EuclideanSpace.single j 1) * f w := by
    intro i j
    refine integral_congr_ae ?_
    have hp := (integrable_prod_iff (hcross_entry i j).aestronglyMeasurable).1 (hcross_entry i j)
    filter_upwards [hp.1] with v hv
    by_cases h0 : gradient f v i = 0
    · simp [h0]
    · congr 1
      have hw_int : Integrable fun w : V3 => landauMatrix γ (v - w) i j * gradient f w j :=
        (hv.const_mul (gradient f v i)⁻¹).congr (ae_of_all _ fun w => by field_simp)
      have hφ_c1 : ContDiff ℝ 1 (fun w : V3 => landauMatrix γ (v - w) i j) :=
        (contDiff_landauMatrix_entry_of_nonneg hγ i j).comp (contDiff_const.sub contDiff_id)
      have hfd : ∀ w : V3,
          fderiv ℝ (fun z : V3 => landauMatrix γ (v - z) i j) w (EuclideanSpace.single j 1) =
            -fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w) (EuclideanSpace.single j 1) := by
        intro w
        have hd := (((contDiff_landauMatrix_entry_of_nonneg hγ i j).differentiable one_ne_zero
          (v - w)).hasFDerivAt.comp w ((hasFDerivAt_const v w).sub (hasFDerivAt_id w))).fderiv
        change fderiv ℝ ((fun z : V3 => landauMatrix γ z i j) ∘ fun z : V3 => v - z) w
          (EuclideanSpace.single j 1) = _
        rw [hd]
        simp
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((hda_f v i j).neg.congr (ae_of_all _ fun w => by
          change -(fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
              (EuclideanSpace.single j 1) * f w) =
            fderiv ℝ (fun z : V3 => landauMatrix γ (v - z) i j) w
              (EuclideanSpace.single j 1) * f w
          rw [hfd w]; ring))
        (hw_int.congr (ae_of_all _ fun w => by
          dsimp only
          rw [partial_eq_gradient_coord (hf.differentiable one_ne_zero) j w]))
        (hprod_a v i j)
        (fun w _ => hφ_c1.differentiable one_ne_zero w)
        (fun w _ => hf.differentiable one_ne_zero w)
      simp_rw [partial_eq_gradient_coord (hf.differentiable one_ne_zero) j, hfd, neg_mul,
        integral_neg, neg_neg] at hibp
      exact hibp
  have hsum_step1 : ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ v : V3, gradient f v i * ∫ w : V3, landauMatrix γ (v - w) i j * gradient f w j =
      ∑ i : Fin 3, ∫ p : V3 × V3, gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hstep1 i]
    have hda_v : ∀ j : Fin 3, Integrable fun v : V3 =>
        gradient f v i * ∫ w : V3, fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
          (EuclideanSpace.single j 1) * f w := fun j =>
      ((hcross_da i j).integral_prod_left).congr (ae_of_all _ fun v => by
        dsimp only; exact integral_const_mul _ _)
    rw [← integral_finsetSum _ fun j _ => hda_v j,
      show (∫ p : V3 × V3, gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2)) =
        ∫ v : V3, ∫ w : V3, gradient f v i * (landauDrift γ (v - w) i * f w) from
        integral_prod _ (hdrift_entry i)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    rw [show (gradient f v i * ∑ j : Fin 3, ∫ w : V3,
          fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
            (EuclideanSpace.single j 1) * f w) =
        gradient f v i * ∫ w : V3, ∑ j : Fin 3,
          fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
            (EuclideanSpace.single j 1) * f w by
      rw [← integral_finsetSum _ fun j _ => hda_f v i j]]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hne_v : ∀ᵐ w : V3 ∂volume, v - w ≠ 0 := by
      rw [ae_iff]
      have : {w : V3 | ¬ v - w ≠ 0} = {v} := by ext w; simp [sub_eq_zero, eq_comm]
      rw [this]; simp
    filter_upwards [hne_v] with w hw
    rw [← Finset.sum_mul, sum_partial_landauMatrix hw i]
  rw [hsum_step1]
  have hstep2 : ∀ i : Fin 3,
      ∫ p : V3 × V3, gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2) =
        ∫ p : V3 × V3, -fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
          (EuclideanSpace.single i 1) * (f p.1 * f p.2) := by
    intro i
    have hsw_int : Integrable fun p : V3 × V3 =>
        gradient f p.2 i * (landauDrift γ (p.2 - p.1) i * f p.1) :=
      (hswap_mp.integrable_comp_emb eSwap.measurableEmbedding).2 (hdrift_entry i)
    have hp := (integrable_prod_iff hsw_int.aestronglyMeasurable).1 hsw_int
    rw [show (∫ p : V3 × V3, gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2)) =
        ∫ w : V3, ∫ v : V3, gradient f v i * (landauDrift γ (v - w) i * f w) from
        integral_prod_symm _ (hdrift_entry i),
      show (∫ p : V3 × V3, -fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
          (EuclideanSpace.single i 1) * (f p.1 * f p.2)) =
        ∫ w : V3, ∫ v : V3, -fderiv ℝ (fun z : V3 => landauDrift γ z i) (v - w)
          (EuclideanSpace.single i 1) * (f v * f w) from
        integral_prod_symm _ ((hdb_p i).neg.congr (ae_of_all _ fun p => by
          simp only [Pi.neg_apply]; ring))]
    refine integral_congr_ae ?_
    filter_upwards [hp.1] with w hw
    have hw_int : Integrable fun v : V3 => landauDrift γ (v - w) i * gradient f v i := by
      have h0 : f w ≠ 0 := (hpos w).ne'
      exact (hw.const_mul (f w)⁻¹).congr (ae_of_all _ fun v => by field_simp)
    have hφ_c1 : ContDiff ℝ 1 (fun v : V3 => landauDrift γ (v - w) i) :=
      (contDiff_landauDrift_coord_of_nonneg hγ i).comp (contDiff_id.sub contDiff_const)
    have hfd : ∀ v : V3,
        fderiv ℝ (fun z : V3 => landauDrift γ (z - w) i) v (EuclideanSpace.single i 1) =
          fderiv ℝ (fun z : V3 => landauDrift γ z i) (v - w) (EuclideanSpace.single i 1) := by
      intro v
      have hd := (((contDiff_landauDrift_coord_of_nonneg hγ i).differentiable one_ne_zero
        (v - w)).hasFDerivAt.comp v
          (show HasFDerivAt (fun z : V3 => z - w) (ContinuousLinearMap.id ℝ V3) v from
            (hasFDerivAt_id v).sub_const w)).fderiv
      change fderiv ℝ ((fun z : V3 => landauDrift γ z i) ∘ fun z : V3 => z - w) v
        (EuclideanSpace.single i 1) = _
      rw [hd]
      simp
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdb_f w i).congr (ae_of_all _ fun v => by dsimp only; rw [hfd v]))
      (hw_int.congr (ae_of_all _ fun v => by
        dsimp only
        rw [partial_eq_gradient_coord (hf.differentiable one_ne_zero) i v]))
      (hprod_b w i)
      (fun v _ => hφ_c1.differentiable one_ne_zero v)
      (fun v _ => hf.differentiable one_ne_zero v)
    simp_rw [partial_eq_gradient_coord (hf.differentiable one_ne_zero) i, hfd] at hibp
    have hlhs : ∫ v : V3, gradient f v i * (landauDrift γ (v - w) i * f w) =
        f w * ∫ v : V3, landauDrift γ (v - w) i * gradient f v i := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => by ring)
    rw [hlhs, hibp, mul_neg, ← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  simp_rw [hstep2]
  rw [← integral_finsetSum _ fun i _ => (hdb_p i).neg.congr (ae_of_all _ fun p => by
    simp only [Pi.neg_apply]; ring)]
  have hsum_drift : (fun p : V3 × V3 =>
      ∑ i : Fin 3, -fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
        (EuclideanSpace.single i 1) * (f p.1 * f p.2)) =ᵐ[volume]
      fun p : V3 × V3 => 2 * (γ + 3) * (‖p.1 - p.2‖ ^ γ * (f p.1 * f p.2)) := by
    filter_upwards [ae_ne_prod] with p hne
    have hne' : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hne
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_partial_landauDrift hne']
    ring
  rw [integral_congr_ae hsum_drift, integral_const_mul]

/-- **Desvillettes–Villani (2000) coercive weighted Fisher-information lower bound for hard
potentials (`γ ∈ [0, 1]`).** Proves both finiteness of the weighted Fisher information integrand
and the coercive lower bound, using the Bochner form `dv_matrix_coercivity_isotropic` (`hconv`). -/
theorem dv_fisher_coercivity_hard {γ : ℝ} (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ 1)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hH : Integrable fun v : V3 => f v * Real.log (f v))
    {M₀ M₁ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hM_hi : mass f ≤ M₁) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀)
    (hconv : ∀ v : V3, Integrable fun w : V3 =>
      landauQuadForm γ (v - w) (gradient (fun z => Real.log (f z)) v) * f w)
    (hconv_v : Integrable fun v : V3 =>
      f v * convolvedLandauQuadForm γ f v (gradient (fun z => Real.log (f z)) v))
    (hdiag : Integrable fun p : V3 × V3 =>
      f p.1 * f p.2 * landauQuadForm γ (p.1 - p.2) (gradient (fun v => Real.log (f v)) p.1))
    (hcross : Integrable fun p : V3 × V3 =>
      f p.1 * f p.2 * ⟪gradient (fun v => Real.log (f v)) p.1,
        landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (f v)) p.2)⟫)
    (hprod_a : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 => landauMatrix γ (v - w) i j * f w)
    (hda_f : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 =>
        fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w) (EuclideanSpace.single j 1) * f w)
    (hprod_b : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 => landauDrift γ (v - w) i * f v)
    (hdb_f : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (v - w) (EuclideanSpace.single i 1) * f v)
    (hcross_entry : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient f p.2 j))
    (hcross_da : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (p.1 - p.2)
          (EuclideanSpace.single j 1) * f p.2))
    (hdrift_entry : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient f p.1 i * (landauDrift γ (p.1 - p.2) i * f p.2))
    (hdb_p : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
          (EuclideanSpace.single i 1) * (f p.1 * f p.2))
    (hpow_int : Integrable fun p : V3 × V3 => ‖p.1 - p.2‖ ^ γ * (f p.1 * f p.2)) :
    Integrable (fun v : V3 => (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v)) ∧
      dvCoercivityConst M₀ E₀ H₀ γ * weightedFisherInfo γ f -
          2 * (γ + 3) * (M₁ ^ 2 + 4 * M₁ * E₀) ≤
        landauEntropyDissipation γ f := by
  have hpt : ∀ v : V3,
      dvCoercivityConst M₀ E₀ H₀ γ * ((1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v)) ≤
        f v * convolvedLandauQuadForm γ f v (gradient (fun z => Real.log (f z)) v) := by
    intro v
    have hprop4 := dv_matrix_coercivity_isotropic γ (fun w => (hpos w).le) hf_int hE hH
      hM₀ hE₀ hM_le hE_le hH_le v (gradient (fun z => Real.log (f z)) v) (hconv v)
    have hwt : (1 + ‖v‖ ^ 2) ^ (γ / 2) ≤ (1 + ‖v‖) ^ γ := by
      have hsq : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
      have h := Real.rpow_le_rpow (by positivity) hsq (show 0 ≤ γ / 2 by linarith)
      rwa [← Real.rpow_two (1 + ‖v‖), ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (γ / 2) = γ by ring] at h
    calc dvCoercivityConst M₀ E₀ H₀ γ * ((1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v))
        = (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖ ^ 2) ^ (γ / 2)) *
            (f v * ‖gradient (fun z => Real.log (f z)) v‖ ^ 2) := by
          rw [norm_sq_gradient_div_eq_mul_log (hf.differentiable one_ne_zero v) (hpos v)]; ring
      _ ≤ (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ) *
            (f v * ‖gradient (fun z => Real.log (f z)) v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwt (dvCoercivityConst_pos hM₀).le)
            (mul_nonneg (hpos v).le (sq_nonneg _))
      _ = f v * (dvCoercivityConst M₀ E₀ H₀ γ * (1 + ‖v‖) ^ γ *
            ‖gradient (fun z => Real.log (f z)) v‖ ^ 2) := by ring
      _ ≤ f v * convolvedLandauQuadForm γ f v (gradient (fun z => Real.log (f z)) v) :=
          mul_le_mul_of_nonneg_left hprop4 (hpos v).le
  have hI : Integrable fun v : V3 =>
      (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient f v‖ ^ 2 / f v) := by
    have hcpos := dvCoercivityConst_pos (M₀ := M₀) (E₀ := E₀) (H₀ := H₀) (γ := γ) hM₀
    refine (hconv_v.const_mul (dvCoercivityConst M₀ E₀ H₀ γ)⁻¹).mono' ?_ (ae_of_all _ fun v => ?_)
    · have hgc : Continuous (gradient f) :=
        (InnerProductSpace.toDual ℝ V3).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
      exact ((contDiff_one_add_norm_sq_rpow (γ / 2)).continuous.mul
        ((hgc.norm.pow 2).div hf.continuous fun v => (hpos v).ne')).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (div_nonneg (sq_nonneg _) (hpos v).le))]
      have := mul_le_mul_of_nonneg_left (hpt v) (inv_nonneg.2 hcpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at this
  refine ⟨hI, ?_⟩
  have hiden := landau_dissipation_eq_convolved_sub_drift hγ_lo hf hpos hdiag hcross
    hprod_a hda_f hprod_b hdb_f hcross_entry hcross_da hdrift_entry hdb_p
  rw [hiden]
  have h1 : dvCoercivityConst M₀ E₀ H₀ γ * weightedFisherInfo γ f ≤
      ∫ v : V3, f v * convolvedLandauQuadForm γ f v (gradient (fun z => Real.log (f z)) v) := by
    unfold weightedFisherInfo
    rw [← integral_const_mul]
    exact integral_mono (hI.const_mul _) hconv_v hpt
  have h2 : ∫ p : V3 × V3, ‖p.1 - p.2‖ ^ γ * (f p.1 * f p.2) ≤ M₁ ^ 2 + 4 * M₁ * E₀ := by
    have hdom_int : Integrable fun p : V3 × V3 =>
        f p.1 * f p.2 + 2 * ((‖p.1‖ ^ 2 * f p.1) * f p.2) + 2 * (f p.1 * (‖p.2‖ ^ 2 * f p.2)) :=
      ((hf_int.mul_prod hf_int).add ((hE.mul_prod hf_int).const_mul 2)).add
        ((hf_int.mul_prod hE).const_mul 2)
    calc ∫ p : V3 × V3, ‖p.1 - p.2‖ ^ γ * (f p.1 * f p.2)
        ≤ ∫ p : V3 × V3, (f p.1 * f p.2 + 2 * ((‖p.1‖ ^ 2 * f p.1) * f p.2) +
            2 * (f p.1 * (‖p.2‖ ^ 2 * f p.2))) := by
          refine integral_mono hpow_int hdom_int fun p => ?_
          have hpow : ‖p.1 - p.2‖ ^ γ ≤ 1 + 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
            have h1 : ‖p.1 - p.2‖ ^ γ ≤ 1 + ‖p.1 - p.2‖ ^ 2 := by
              by_cases hlt : ‖p.1 - p.2‖ ≤ 1
              · have := Real.rpow_le_one (norm_nonneg _) hlt hγ_lo
                linarith [sq_nonneg ‖p.1 - p.2‖]
              · push Not at hlt
                have hle1 : ‖p.1 - p.2‖ ^ γ ≤ ‖p.1 - p.2‖ ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hlt.le hγ_hi
                rw [Real.rpow_one] at hle1
                nlinarith [sq_nonneg (‖p.1 - p.2‖ - 1)]
            have h2 : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
              have htri := norm_sub_le p.1 p.2
              have := pow_le_pow_left₀ (norm_nonneg _) htri 2
              nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
            linarith
          have := mul_le_mul_of_nonneg_right hpow (mul_pos (hpos p.1) (hpos p.2)).le
          linarith
      _ = mass f * mass f + 2 * (energy f * mass f) + 2 * (mass f * energy f) := by
          rw [Measure.volume_eq_prod]
          have hi1 : Integrable (fun p : V3 × V3 => f p.1 * f p.2) (volume.prod volume) :=
            hf_int.mul_prod hf_int
          have hi2 : Integrable (fun p : V3 × V3 => 2 * (‖p.1‖ ^ 2 * f p.1 * f p.2))
              (volume.prod volume) := (hE.mul_prod hf_int).const_mul 2
          have hi3 : Integrable (fun p : V3 × V3 => 2 * (f p.1 * (‖p.2‖ ^ 2 * f p.2)))
              (volume.prod volume) := (hf_int.mul_prod hE).const_mul 2
          have hi12 : Integrable
              (fun p : V3 × V3 => f p.1 * f p.2 + 2 * (‖p.1‖ ^ 2 * f p.1 * f p.2))
              (volume.prod volume) := hi1.add hi2
          rw [integral_add hi12 hi3, integral_add hi1 hi2,
            integral_const_mul, integral_const_mul,
            integral_prod_mul f f,
            integral_prod_mul (fun v => ‖v‖ ^ 2 * f v) f,
            integral_prod_mul f (fun v => ‖v‖ ^ 2 * f v)]
          rfl
      _ ≤ M₁ ^ 2 + 4 * M₁ * E₀ := by
          have hm0 : 0 ≤ mass f := integral_nonneg fun v => (hpos v).le
          have he0 : 0 ≤ energy f := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hpos v).le
          nlinarith
  have hc0 : 0 ≤ 2 * (γ + 3) := by linarith
  nlinarith

/-! ### Zero-deficit coercivity for Maxwell molecules (`γ = 0`) -/

/-- For a positive `C¹` density with finite second moment and finite Fisher information,
`∫ (v_j - u_j) ∂_j f(v) dv = -mass f`. -/
theorem integral_centered_coord_mul_partial_eq_neg {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ‖gradient f v‖ ^ 2 / f v)
    (u : V3) (j : Fin 3) :
    ∫ v : V3, (v j - u j) * fderiv ℝ f v (EuclideanSpace.single j 1) = -mass f := by
  have hprod : Integrable fun v : V3 => (v j - u j) * f v := by
    have hc := integrable_coord_mul (fun v => (hpos v).le) hf_int hE j
    exact (hc.sub (hf_int.const_mul (u j))).congr (ae_of_all _ fun v => by simp only [Pi.sub_apply]; ring)
  have h1 : Integrable fun v : V3 => (v j - u j) * fderiv ℝ f v (EuclideanSpace.single j 1) := by
    refine (((hf_int.add hE).const_mul (2 + 2 * ‖u‖ ^ 2)).add hI).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).mul
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, partial_eq_gradient_coord (hf.differentiable one_ne_zero) j v]
    have hgj : |gradient f v j| ≤ ‖gradient f v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f v) j
    set a := |v j - u j| * Real.sqrt (f v)
    set b := |gradient f v j| / Real.sqrt (f v)
    have hab : a * b = |v j - u j| * |gradient f v j| := by
      simp only [a, b]; have := (Real.sqrt_pos.2 (hpos v)).ne'; field_simp
    have ham : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (f v + ‖v‖ ^ 2 * f v) := by
      simp only [a, mul_pow, Real.sq_sqrt (hpos v).le]
      have hsub : |v j - u j| ≤ ‖v‖ + ‖u‖ :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j))
      have hsq : |v j - u j| ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
        calc _ ≤ (‖v‖ + ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2
          _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - ‖u‖), sq_nonneg ‖v‖, sq_nonneg ‖u‖]
      nlinarith [hpos v]
    have hb2 : b ^ 2 ≤ ‖gradient f v‖ ^ 2 / f v := by
      simp only [b, div_pow, Real.sq_sqrt (hpos v).le]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hgj 2) (hpos v).le
    simp only [Pi.add_apply]
    linarith
  have hfd : ∀ v : V3, fderiv ℝ (fun z : V3 => z j - u j) v (EuclideanSpace.single j 1) = 1 := by
    intro v
    have hd : HasFDerivAt (fun z : V3 => z j - u j) (EuclideanSpace.proj (𝕜 := ℝ) j) v :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := v)).sub_const (u j)
    rw [hd.fderiv]; simp
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hf_int.congr (ae_of_all _ fun v => by
      change f v = fderiv ℝ (fun z : V3 => z j - u j) v (EuclideanSpace.single j 1) * f v
      rw [hfd v, one_mul]))
    h1
    hprod
    (fun v _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).differentiable
      one_ne_zero v)
    (fun v _ => hf.differentiable one_ne_zero v)
  change ∫ v : V3, (v j - u j) * fderiv ℝ f v (EuclideanSpace.single j 1) =
    -∫ v : V3, fderiv ℝ (fun z : V3 => z j - u j) v (EuclideanSpace.single j 1) * f v at hibp
  simp_rw [hfd, one_mul] at hibp
  exact hibp

/-- Exact identity relating `relativeFisherInfo f = I(f) - 3 m(f) / T(f)` to the squared log-ratio
gradient `∫ f(v) ‖∇ log(f(v) / M_f(v))‖² dv`. -/
theorem relativeFisherInfo_eq_integral_log_ratio {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ‖gradient f v‖ ^ 2 / f v) :
    relativeFisherInfo f =
      ∫ v : V3, f v * ‖gradient (fun w => Real.log (f w / localMaxwellian f w)) v‖ ^ 2 := by
  have hm := mass_pos_of_cont_pos hf_int hf.continuous hpos
  set u := meanVelocity f
  set T := temperature f
  have hvar_int : Integrable fun v : V3 => f v * ‖v - u‖ ^ 2 := by
    refine ((hf_int.add hE).const_mul (2 + 2 * ‖u‖ ^ 2)).mono'
      (hf.continuous.mul ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hpos v).le (sq_nonneg _))]
    have htr : ‖v - u‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2
      nlinarith [sq_nonneg (‖v‖ - ‖u‖), sq_nonneg ‖v‖, sq_nonneg ‖u‖]
    simp only [Pi.add_apply]; nlinarith [hpos v]
  have hT : 0 < T := temperature_pos_of_cont_pos hf_int hvar_int hf.continuous hpos
  have hvar_eq : ∫ v : V3, f v * ‖v - u‖ ^ 2 = 3 * mass f * T := by
    have : T = (3 * mass f)⁻¹ * ∫ v : V3, f v * ‖v - u‖ ^ 2 := by
      simp only [T, temperature, finrank_euclideanSpace_fin, u]
      norm_num
    have hne : 3 * mass f ≠ 0 := by positivity
    rw [this]; field_simp
  have hlog_grad : ∀ v : V3,
      gradient (fun w => Real.log (f w / localMaxwellian f w)) v =
        gradient (fun w => Real.log (f w)) v + T⁻¹ • (v - u) := by
    intro v
    have hfun : (fun w : V3 => Real.log (f w / localMaxwellian f w)) =
        fun w : V3 => Real.log (f w) - Real.log (maxwellian (mass f) u T w) := by
      ext w
      exact Real.log_div (hpos w).ne' (maxwellian_pos hm u hT w).ne'
    rw [hfun]
    have h1 := ((hf.differentiable one_ne_zero v).log (hpos v).ne').hasGradientAt
    have h2 : HasGradientAt (fun w : V3 => Real.log (maxwellian (mass f) u T w))
        ((-T⁻¹) • (v - u)) v := by
      have hdiff : DifferentiableAt ℝ (fun w : V3 => Real.log (maxwellian (mass f) u T w)) v := by
        have hM : DifferentiableAt ℝ (maxwellian (mass f) u T) v := by
          have heqM : maxwellian (mass f) u T = fun w : V3 =>
              (mass f / (2 * Real.pi * T) ^ ((Module.finrank ℝ V3 : ℝ) / 2)) *
                Real.exp (-(‖w - u‖ ^ 2) * (2 * T)⁻¹) := by
            ext w; unfold maxwellian; simp [div_eq_mul_inv]
          rw [heqM]
          exact (((hasStrictFDerivAt_norm_sq (v - u)).hasFDerivAt.comp v
            ((hasFDerivAt_id v).sub_const u)).neg.mul_const
            (2 * T)⁻¹).exp.const_mul _ |>.differentiableAt
        exact hM.log (maxwellian_pos hm u hT v).ne'
      rw [← gradient_log_maxwellian (mass f) hm u hT v]
      exact hdiff.hasGradientAt
    have hsub : HasGradientAt
        (fun w : V3 => Real.log (f w) - Real.log (maxwellian (mass f) u T w))
        (gradient (fun w : V3 => Real.log (f w)) v - (-T⁻¹) • (v - u)) v := by
      rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
      refine (h1.sub h2).congr_fderiv ?_
      rw [map_sub]
    rw [hsub.gradient, neg_smul, sub_neg_eq_add]
  have hcross_int : Integrable fun v : V3 => ⟪v - u, gradient f v⟫ := by
    refine (((hf_int.add hE).const_mul (2 + 2 * ‖u‖ ^ 2)).add hI).mono'
      (((continuous_id.sub continuous_const).inner
        ((InnerProductSpace.toDual ℝ V3).symm.continuous.comp
          (hf.continuous_fderiv one_ne_zero))).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (v - u) (gradient f v)
    set a := ‖v - u‖ * Real.sqrt (f v)
    set b := ‖gradient f v‖ / Real.sqrt (f v)
    have hab : a * b = ‖v - u‖ * ‖gradient f v‖ := by
      simp only [a, b]; have := (Real.sqrt_pos.2 (hpos v)).ne'; field_simp
    have ham : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (f v + ‖v‖ ^ 2 * f v) := by
      simp only [a, mul_pow, Real.sq_sqrt (hpos v).le]
      have htr : ‖v - u‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2
        nlinarith [sq_nonneg (‖v‖ - ‖u‖), sq_nonneg ‖v‖, sq_nonneg ‖u‖]
      nlinarith [hpos v, htr]
    have hb2 : b ^ 2 = ‖gradient f v‖ ^ 2 / f v := by
      simp only [b, div_pow, Real.sq_sqrt (hpos v).le]
    simp only [Pi.add_apply]; linarith
  have hcross_val : ∫ v : V3, ⟪v - u, gradient f v⟫ = -3 * mass f := by
    have hsum : (fun v : V3 => ⟪v - u, gradient f v⟫) = fun v : V3 =>
        ∑ j : Fin 3, (v j - u j) * fderiv ℝ f v (EuclideanSpace.single j 1) := by
      ext v
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm, PiLp.sub_apply, partial_eq_gradient_coord (hf.differentiable one_ne_zero) j v]
    rw [hsum, integral_finsetSum _ fun j _ => by
      refine (((hf_int.add hE).const_mul (2 + 2 * ‖u‖ ^ 2)).add hI).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).mul
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, partial_eq_gradient_coord (hf.differentiable one_ne_zero) j v]
      have hgj : |gradient f v j| ≤ ‖gradient f v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f v) j
      set a := |v j - u j| * Real.sqrt (f v)
      set b := |gradient f v j| / Real.sqrt (f v)
      have hab : a * b = |v j - u j| * |gradient f v j| := by
        simp only [a, b]; have := (Real.sqrt_pos.2 (hpos v)).ne'; field_simp
      have ham : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have ha2 : a ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (f v + ‖v‖ ^ 2 * f v) := by
        simp only [a, mul_pow, Real.sq_sqrt (hpos v).le]
        have hsub : |v j - u j| ≤ ‖v‖ + ‖u‖ :=
          (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j))
        have hsq : |v j - u j| ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
          calc _ ≤ (‖v‖ + ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2
            _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - ‖u‖), sq_nonneg ‖v‖, sq_nonneg ‖u‖]
        nlinarith [hpos v]
      have hb2 : b ^ 2 ≤ ‖gradient f v‖ ^ 2 / f v := by
        simp only [b, div_pow, Real.sq_sqrt (hpos v).le]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hgj 2) (hpos v).le
      simp only [Pi.add_apply]; linarith]
    simp_rw [integral_centered_coord_mul_partial_eq_neg hf hpos hf_int hE hI u]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hexp : (fun v : V3 => f v * ‖gradient (fun w => Real.log (f w / localMaxwellian f w)) v‖ ^ 2) =
      fun v : V3 => ‖gradient f v‖ ^ 2 / f v +
        (2 * T⁻¹) * ⟪v - u, gradient f v⟫ + T⁻¹ ^ 2 * (f v * ‖v - u‖ ^ 2) := by
    ext v
    rw [hlog_grad v, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le),
      mul_pow, real_inner_smul_right, real_inner_comm (v - u) (gradient (fun w => Real.log (f w)) v)]
    have h1 := norm_sq_gradient_div_eq_mul_log (hf.differentiable one_ne_zero v) (hpos v)
    have h2 : f v * ⟪v - u, gradient (fun w => Real.log (f w)) v⟫ = ⟪v - u, gradient f v⟫ := by
      rw [gradient_log_eq (hf.differentiable one_ne_zero v) (hpos v).ne', real_inner_smul_right]
      have hne : f v ≠ 0 := (hpos v).ne'
      field_simp
    calc f v * (‖gradient (fun w => Real.log (f w)) v‖ ^ 2 +
            2 * (T⁻¹ * ⟪v - u, gradient (fun w => Real.log (f w)) v⟫) + T⁻¹ ^ 2 * ‖v - u‖ ^ 2)
        = (f v * ‖gradient (fun w => Real.log (f w)) v‖ ^ 2) +
            2 * T⁻¹ * (f v * ⟪v - u, gradient (fun w => Real.log (f w)) v⟫) +
            T⁻¹ ^ 2 * (f v * ‖v - u‖ ^ 2) := by ring
      _ = ‖gradient f v‖ ^ 2 / f v + 2 * T⁻¹ * ⟪v - u, gradient f v⟫ +
            T⁻¹ ^ 2 * (f v * ‖v - u‖ ^ 2) := by rw [← h1, h2]
  rw [hexp, integral_add
      (f := fun v : V3 => ‖gradient f v‖ ^ 2 / f v + (2 * T⁻¹) * ⟪v - u, gradient f v⟫)
      (g := fun v : V3 => T⁻¹ ^ 2 * (f v * ‖v - u‖ ^ 2))
      (hI.add (hcross_int.const_mul _)) (hvar_int.const_mul _),
    integral_add
      (f := fun v : V3 => ‖gradient f v‖ ^ 2 / f v)
      (g := fun v : V3 => (2 * T⁻¹) * ⟪v - u, gradient f v⟫)
      hI (hcross_int.const_mul _),
    integral_const_mul, integral_const_mul,
    hcross_val, hvar_eq]
  unfold relativeFisherInfo fisherInfo
  have hTne : temperature f ≠ 0 := hT.ne'
  dsimp only [T]
  field_simp
  ring

theorem relativeFisherInfo_nonneg {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hI : Integrable fun v : V3 => ‖gradient f v‖ ^ 2 / f v) :
    0 ≤ relativeFisherInfo f := by
  rw [relativeFisherInfo_eq_integral_log_ratio hf hpos hf_int hE hI]
  exact integral_nonneg fun v => mul_nonneg (hpos v).le (sq_nonneg _)

/-- Integration by parts identity for the radially cut-off off-diagonal cross component in the
Maxwell-molecule (`γ = 0`) Fisher-information coercivity proof. -/
private lemma maxwell_cutoff_ibp_eq {f' : V3 → ℝ} {u v : V3} {i j : Fin 3}
    (hf'_c1 : ContDiff ℝ 1 f') (hf'_pos : ∀ w, 0 < f' w)
    (hij : i ≠ j) (n : ℕ) :
    ∫ w : V3, f' w * radialCutoff ((n : ℝ) + 1) w * (w i - u i) *
        crossComp (v - w) (gradient (fun z => Real.log (f' z)) v -
          gradient (fun z => Real.log (f' z)) w) i j =
      ∫ w : V3, (
        ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) *
          gradient (fun z => Real.log (f' z)) v j * radialCutoff ((n : ℝ) + 1) w -
        ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) *
          gradient (fun z => Real.log (f' z)) v i * radialCutoff ((n : ℝ) + 1) w +
        (v i - w i) * (w i - u i) *
          fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1) -
        (v j - w j) * (w i - u i) *
          fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1) -
        ((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w
      ) * f' w := by
  let g' : V3 → V3 := gradient (fun z => Real.log (f' z))
  let χ : V3 → ℝ := radialCutoff ((n : ℝ) + 1)
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hχ_c1 : ContDiff ℝ 1 χ := (isC1TestOn_radialCutoff hR).1
  have hχ_cs : HasCompactSupport χ := (isC1TestOn_radialCutoff hR).2.1
  have hfg : ∀ v k, f' v * g' v k = fderiv ℝ f' v (EuclideanSpace.single k 1) := fun v k => by
    dsimp only [g']
    rw [partial_eq_gradient_coord (hf'_c1.differentiable one_ne_zero) k v,
      gradient_log_eq (hf'_c1.differentiable one_ne_zero v) (hf'_pos v).ne',
      PiLp.smul_apply, smul_eq_mul]
    have hne : f' v ≠ 0 := (hf'_pos v).ne'; field_simp
  have hφ1_c1 : ContDiff ℝ 1 (fun w : V3 => (v i - w i) * (w i - u i) * f' w) :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)).mul hf'_c1
  have hφ2_c1 : ContDiff ℝ 1 (fun w : V3 => (v j - w j) * (w i - u i) * f' w) :=
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)).mul hf'_c1
  have hibp1 := integral_mul_partial_radialCutoff hφ1_c1 hR j
  have hibp2 := integral_mul_partial_radialCutoff hφ2_c1 hR i
  have hfd1 : ∀ w : V3,
      fderiv ℝ (fun z : V3 => (v i - z i) * (z i - u i) * f' z) w (EuclideanSpace.single j 1) =
        (v i - w i) * (w i - u i) * (f' w * g' w j) := by
    intro w
    have hfd : HasFDerivAt (fun z : V3 => (v i - z i) * (z i - u i) * f' z) _ w :=
      ((((hasFDerivAt_const (v i) w).sub (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (u i))).mul
        (hf'_c1.differentiable one_ne_zero w).hasFDerivAt)
    rw [hfd.fderiv]
    simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, Pi.sub_apply,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, ite_eq_right hij, ← hfg w j]
    ring
  have hfd2 : ∀ w : V3,
      fderiv ℝ (fun z : V3 => (v j - z j) * (z i - u i) * f' z) w (EuclideanSpace.single i 1) =
        ((v j - u j) - (w j - u j)) * f' w + (v j - w j) * (w i - u i) * (f' w * g' w i) := by
    intro w
    have hfd : HasFDerivAt (fun z : V3 => (v j - z j) * (z i - u i) * f' z) _ w :=
      ((((hasFDerivAt_const (v j) w).sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (u i))).mul
        (hf'_c1.differentiable one_ne_zero w).hasFDerivAt)
    rw [hfd.fderiv]
    simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, Pi.sub_apply,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, ite_true, ite_eq_right (Ne.symm hij),
      ← hfg w i]
    ring
  simp_rw [hfd1] at hibp1
  simp_rw [hfd2] at hibp2
  have hci : ∀ (ψ : V3 → ℝ), Continuous ψ →
      Integrable (fun w : V3 => ψ w * χ w) := fun ψ hψ =>
    (hψ.mul hχ_c1.continuous).integrable_of_hasCompactSupport hχ_cs.mul_left
  have hcid : ∀ (ψ : V3 → ℝ) (k : Fin 3), Continuous ψ →
      Integrable (fun w : V3 => ψ w * fderiv ℝ χ w (EuclideanSpace.single k 1)) := fun ψ k hψ =>
    (hψ.mul ((isC1TestOn_radialCutoff hR).continuous_fderiv_apply _)).integrable_of_hasCompactSupport
      ((hχ_cs.fderiv_apply ℝ _).mul_left)
  have hfc := hf'_c1.continuous
  have hlogc := continuous_gradient_log hf'_c1 hf'_pos
  have hcoord : ∀ k : Fin 3, Continuous (fun w : V3 => w k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hgc : ∀ k : Fin 3, Continuous (fun w : V3 => g' w k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hlogc
  have hi1 := hci (fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w)
    (((((continuous_const.mul ((hcoord i).sub continuous_const)).sub
      (((hcoord i).sub continuous_const).pow 2)).mul continuous_const).mul hfc))
  have hi2 := hci (fun w => ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w)
    (((((continuous_const.mul ((hcoord i).sub continuous_const)).sub
      (((hcoord i).sub continuous_const).mul ((hcoord j).sub continuous_const))).mul
      continuous_const).mul hfc))
  have hi3 := hci (fun w => (v i - w i) * (w i - u i) * (f' w * g' w j))
    (((continuous_const.sub (hcoord i)).mul ((hcoord i).sub continuous_const)).mul (hfc.mul (hgc j)))
  have hi4 := hci (fun w => (v j - w j) * (w i - u i) * (f' w * g' w i))
    (((continuous_const.sub (hcoord j)).mul ((hcoord i).sub continuous_const)).mul (hfc.mul (hgc i)))
  have hi5 := hci (fun w => ((v j - u j) - (w j - u j)) * f' w)
    ((continuous_const.sub ((hcoord j).sub continuous_const)).mul hfc)
  have hd3 := hcid (fun w => (v i - w i) * (w i - u i) * f' w) j
    (((continuous_const.sub (hcoord i)).mul ((hcoord i).sub continuous_const)).mul hfc)
  have hd4 := hcid (fun w => (v j - w j) * (w i - u i) * f' w) i
    (((continuous_const.sub (hcoord j)).mul ((hcoord i).sub continuous_const)).mul hfc)
  have hA_split :
      (∫ w : V3, f' w * χ w * (w i - u i) * crossComp (v - w) (g' v - g' w) i j) =
        (∫ w : V3, ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w) -
        (∫ w : V3, ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w) -
        (∫ w : V3, (v i - w i) * (w i - u i) * (f' w * g' w j) * χ w) +
        (∫ w : V3, (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w) := by
    rw [show (fun w : V3 => f' w * χ w * (w i - u i) * crossComp (v - w) (g' v - g' w) i j) =
        fun w : V3 => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w -
          (v i - w i) * (w i - u i) * (f' w * g' w j) * χ w +
          (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w by
      ext w; simp only [crossComp, PiLp.sub_apply]; ring]
    rw [integral_add
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w -
          (v i - w i) * (w i - u i) * (f' w * g' w j) * χ w)
        (g := fun w => (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w)
        ((hi1.sub hi2).sub hi3) hi4,
      integral_sub
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w)
        (g := fun w => (v i - w i) * (w i - u i) * (f' w * g' w j) * χ w)
        (hi1.sub hi2) hi3,
      integral_sub
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w)
        (g := fun w => ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w)
        hi1 hi2]
  have hi3_eq : -(∫ w : V3, (v i - w i) * (w i - u i) * (f' w * g' w j) * χ w) =
      ∫ w : V3, (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1) := by
    linarith only [hibp1]
  have hi4_eq : (∫ w : V3, (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w) =
      -(∫ w : V3, (v j - w j) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single i 1)) -
      (∫ w : V3, ((v j - u j) - (w j - u j)) * f' w * χ w) := by
    have hsplit : (fun w : V3 => (((v j - u j) - (w j - u j)) * f' w +
        (v j - w j) * (w i - u i) * (f' w * g' w i)) * χ w) =
        fun w : V3 => ((v j - u j) - (w j - u j)) * f' w * χ w +
          (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w := by ext w; ring
    rw [hsplit,
      integral_add
        (f := fun w => ((v j - u j) - (w j - u j)) * f' w * χ w)
        (g := fun w => (v j - w j) * (w i - u i) * (f' w * g' w i) * χ w)
        hi5 hi4] at hibp2
    linarith only [hibp2]
  have hrhs_split :
      (∫ w : V3, (
        ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * χ w -
        ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * χ w +
        (v i - w i) * (w i - u i) * fderiv ℝ χ w (EuclideanSpace.single j 1) -
        (v j - w j) * (w i - u i) * fderiv ℝ χ w (EuclideanSpace.single i 1) -
        ((v j - u j) - (w j - u j)) * χ w
      ) * f' w) =
        (∫ w : V3, ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w) -
        (∫ w : V3, ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w) +
        (∫ w : V3, (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1)) -
        (∫ w : V3, (v j - w j) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single i 1)) -
        (∫ w : V3, ((v j - u j) - (w j - u j)) * f' w * χ w) := by
    rw [show (fun w : V3 => (
          ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * χ w +
          (v i - w i) * (w i - u i) * fderiv ℝ χ w (EuclideanSpace.single j 1) -
          (v j - w j) * (w i - u i) * fderiv ℝ χ w (EuclideanSpace.single i 1) -
          ((v j - u j) - (w j - u j)) * χ w) * f' w) =
        fun w : V3 =>
          ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w +
          (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1) -
          (v j - w j) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single i 1) -
          ((v j - u j) - (w j - u j)) * f' w * χ w by ext w; ring]
    rw [integral_sub
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w +
          (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1) -
          (v j - w j) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single i 1))
        (g := fun w => ((v j - u j) - (w j - u j)) * f' w * χ w)
        (((hi1.sub hi2).add hd3).sub hd4) hi5,
      integral_sub
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w +
          (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1))
        (g := fun w => (v j - w j) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single i 1))
        ((hi1.sub hi2).add hd3) hd4,
      integral_add
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w)
        (g := fun w => (v i - w i) * (w i - u i) * f' w * fderiv ℝ χ w (EuclideanSpace.single j 1))
        (hi1.sub hi2) hd3,
      integral_sub
        (f := fun w => ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * f' w * χ w)
        (g := fun w => ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * f' w * χ w)
        hi1 hi2]
  linarith only [hA_split, hi3_eq, hi4_eq, hrhs_split]

/-- Dominated-convergence limit of the radially cut-off off-diagonal cross integral in the
eigenbasis of the covariance matrix. -/
private lemma maxwell_cutoff_tendsto {f' : V3 → ℝ} {u v : V3} {m : ℝ} {lam : Fin 3 → ℝ}
    {i j : Fin 3}
    (hf'_c1 : ContDiff ℝ 1 f') (hf'_pos : ∀ w, 0 < f' w)
    (hf'_int : Integrable f') (hE' : Integrable fun w : V3 => ‖w‖ ^ 2 * f' w)
    (hmass' : mass f' = m)
    (hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - u k) * f' w = 0)
    (hdiag : ∀ k : Fin 3, ∫ w : V3, (w k - u k) ^ 2 * f' w = m * lam k)
    (hcov_off : ∀ a b : Fin 3, a ≠ b → ∫ w : V3, (w a - u a) * (w b - u b) * f' w = 0)
    (hij : i ≠ j) :
    Tendsto (fun n : ℕ =>
      ∫ w : V3, f' w * radialCutoff ((n : ℝ) + 1) w * (w i - u i) *
        crossComp (v - w) (gradient (fun z => Real.log (f' z)) v -
          gradient (fun z => Real.log (f' z)) w) i j)
      atTop (nhds (-m * lam i * gradient (fun z => Real.log (f' z)) v j - m * (v j - u j))) := by
  let g' : V3 → V3 := gradient (fun z => Real.log (f' z))
  let Cbd : ℝ := (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (|g' v j| + |g' v i| + 6)
  have hdom_int : Integrable fun w : V3 => Cbd * (f' w + ‖w‖ ^ 2 * f' w) :=
    (hf'_int.add hE').const_mul Cbd
  have hcoord : ∀ k : Fin 3, Continuous (fun w : V3 => w k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hquad_bd : ∀ (w : V3) (a b : Fin 3),
      |(v a - w a) * (w b - u b)| ≤ (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    intro w a b
    have h1 : |v a - w a| ≤ ‖v‖ + ‖w‖ := (abs_sub _ _).trans (add_le_add
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w a))
    have h2 : |w b - u b| ≤ ‖w‖ + ‖u‖ := (abs_sub _ _).trans (add_le_add
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w b)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u b))
    rw [abs_mul]
    calc |v a - w a| * |w b - u b|
        ≤ (‖v‖ + ‖w‖) * (‖w‖ + ‖u‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
          have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
          have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
          have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
          have s1 : 0 ≤ (‖v‖ - ‖w‖) ^ 2 := sq_nonneg _
          have s2 : 0 ≤ (‖w‖ - ‖u‖) ^ 2 := sq_nonneg _
          have s3 : 0 ≤ (‖v‖ - ‖u‖) ^ 2 := sq_nonneg _
          have s4 : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := mul_nonneg hv2 hw2
          have s5 : 0 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := mul_nonneg hu2 hw2
          linarith only [hv2, hw2, hu2, s1, s2, s3, s4, s5]
  have ht : Tendsto (fun n : ℕ =>
      ∫ w : V3, f' w * radialCutoff ((n : ℝ) + 1) w * (w i - u i) *
        crossComp (v - w) (g' v - g' w) i j) atTop
      (nhds (∫ w : V3, (
        ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j -
        ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i -
        ((v j - u j) - (w j - u j))) * f' w)) := by
    have hseq_eq : (fun n : ℕ =>
        ∫ w : V3, f' w * radialCutoff ((n : ℝ) + 1) w * (w i - u i) *
          crossComp (v - w) (g' v - g' w) i j) =
        fun n : ℕ => ∫ w : V3, (
          ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w +
          (v i - w i) * (w i - u i) *
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1) -
          (v j - w j) * (w i - u i) *
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1) -
          ((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w) * f' w :=
      funext fun n => maxwell_cutoff_ibp_eq (u := u) (v := v) hf'_c1 hf'_pos hij n
    rw [hseq_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun w => Cbd * (f' w + ‖w‖ ^ 2 * f' w))
      (fun n => by
        have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hχc : Continuous (radialCutoff ((n : ℝ) + 1)) := (isC1TestOn_radialCutoff hR).1.continuous
        have hdχj : Continuous (fun w : V3 =>
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1)) :=
          (isC1TestOn_radialCutoff hR).continuous_fderiv_apply _
        have hdχi : Continuous (fun w : V3 =>
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1)) :=
          (isC1TestOn_radialCutoff hR).continuous_fderiv_apply _
        have hcont : Continuous (fun w : V3 => (
            ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w -
            ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w +
            (v i - w i) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1) -
            (v j - w j) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1) -
            ((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w) * f' w) :=
          (((((((continuous_const.mul ((hcoord i).sub continuous_const)).sub
            (((hcoord i).sub continuous_const).pow 2)).mul continuous_const).mul hχc).sub
            ((((continuous_const.mul ((hcoord i).sub continuous_const)).sub
              (((hcoord i).sub continuous_const).mul ((hcoord j).sub continuous_const))).mul
              continuous_const).mul hχc)).add
            (((continuous_const.sub (hcoord i)).mul ((hcoord i).sub continuous_const)).mul hdχj)).sub
            (((continuous_const.sub (hcoord j)).mul ((hcoord i).sub continuous_const)).mul hdχi)).sub
            ((continuous_const.sub ((hcoord j).sub continuous_const)).mul hχc)
          |>.mul hf'_c1.continuous
        exact hcont.aestronglyMeasurable)
      hdom_int
      (fun n => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf'_pos w)]
      have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hχ0 := radialCutoff_nonneg ((n : ℝ) + 1) w
      have hχ1 := radialCutoff_le_one ((n : ℝ) + 1) w
      have hd_le : ∀ k : Fin 3,
          |fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single k 1)| ≤ 2 := fun k =>
        (abs_partial_radialCutoff_le hR k w).trans
          (div_le_self (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
      have hS_nn : 0 ≤ 2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by positivity
      have hW_nn : 0 ≤ 1 + ‖w‖ ^ 2 := by positivity
      have hc1 : |((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j *
          radialCutoff ((n : ℝ) + 1) w| ≤
          (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * |g' v j| * (1 + ‖w‖ ^ 2) := by
        rw [show (v i - u i) * (w i - u i) - (w i - u i) ^ 2 = (v i - w i) * (w i - u i) by ring,
          abs_mul, abs_mul, abs_of_nonneg hχ0]
        calc |(v i - w i) * (w i - u i)| * |g' v j| * radialCutoff ((n : ℝ) + 1) w
            ≤ ((2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) * |g' v j| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hquad_bd w i i) (abs_nonneg _)) hχ1 hχ0
                (mul_nonneg (mul_nonneg hS_nn hW_nn) (abs_nonneg _))
          _ = _ := by ring
      have hc2 : |((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i *
          radialCutoff ((n : ℝ) + 1) w| ≤
          (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * |g' v i| * (1 + ‖w‖ ^ 2) := by
        rw [show (v j - u j) * (w i - u i) - (w i - u i) * (w j - u j) =
            (v j - w j) * (w i - u i) by ring, abs_mul, abs_mul, abs_of_nonneg hχ0]
        calc |(v j - w j) * (w i - u i)| * |g' v i| * radialCutoff ((n : ℝ) + 1) w
            ≤ ((2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) * |g' v i| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hquad_bd w j i) (abs_nonneg _)) hχ1 hχ0
                (mul_nonneg (mul_nonneg hS_nn hW_nn) (abs_nonneg _))
          _ = _ := by ring
      have hc3 : |(v i - w i) * (w i - u i) *
          fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1)| ≤
          (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by
        rw [abs_mul]
        calc |(v i - w i) * (w i - u i)| *
              |fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1)|
            ≤ ((2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) * 2 :=
              mul_le_mul (hquad_bd w i i) (hd_le j) (abs_nonneg _) (mul_nonneg hS_nn hW_nn)
          _ = _ := by ring
      have hc4 : |(v j - w j) * (w i - u i) *
          fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1)| ≤
          (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by
        rw [abs_mul]
        calc |(v j - w j) * (w i - u i)| *
              |fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1)|
            ≤ ((2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) * 2 :=
              mul_le_mul (hquad_bd w j i) (hd_le i) (abs_nonneg _) (mul_nonneg hS_nn hW_nn)
          _ = _ := by ring
      have hc5 : |((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w| ≤
          (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by
        rw [show (v j - u j) - (w j - u j) = v j - w j by ring, abs_mul, abs_of_nonneg hχ0]
        have h1 : |v j - w j| ≤ ‖v‖ + ‖w‖ := (abs_sub _ _).trans (add_le_add
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j))
        have hlin : ‖v‖ + ‖w‖ ≤ (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by
          have s1 : 0 ≤ (‖v‖ - 1) ^ 2 := sq_nonneg _
          have s2 : 0 ≤ (‖w‖ - 1) ^ 2 := sq_nonneg _
          have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
          have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
          have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
          have s3 : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := mul_nonneg hv2 hw2
          have s4 : 0 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := mul_nonneg hu2 hw2
          linarith only [s1, s2, hv2, hw2, hu2, s3, s4]
        calc |v j - w j| * radialCutoff ((n : ℝ) + 1) w
            ≤ (‖v‖ + ‖w‖) * 1 := mul_le_mul h1 hχ1 hχ0 (by positivity)
          _ ≤ (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by linarith only [hlin]
      have htot : |((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j *
            radialCutoff ((n : ℝ) + 1) w -
          ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i *
            radialCutoff ((n : ℝ) + 1) w +
          (v i - w i) * (w i - u i) *
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1) -
          (v j - w j) * (w i - u i) *
            fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1) -
          ((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w| ≤
          Cbd * (1 + ‖w‖ ^ 2) := by
        have htr1 := abs_sub
          (((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w -
            ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w +
            (v i - w i) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1) -
            (v j - w j) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1))
          (((v j - u j) - (w j - u j)) * radialCutoff ((n : ℝ) + 1) w)
        have htr2 := abs_sub
          (((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w -
            ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w +
            (v i - w i) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1))
          ((v j - w j) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single i 1))
        have htr3 := abs_add_le
          (((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w -
            ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w)
          ((v i - w i) * (w i - u i) * fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single j 1))
        have htr4 := abs_sub
          (((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j * radialCutoff ((n : ℝ) + 1) w)
          (((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i * radialCutoff ((n : ℝ) + 1) w)
        have hCeq : Cbd * (1 + ‖w‖ ^ 2) =
            (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * |g' v j| * (1 + ‖w‖ ^ 2) +
            (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * |g' v i| * (1 + ‖w‖ ^ 2) +
            (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) +
            (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) +
            (2 + 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * 2 * (1 + ‖w‖ ^ 2) := by
          simp only [Cbd]; ring
        linarith only [htr1, htr2, htr3, htr4, hc1, hc2, hc3, hc4, hc5, hCeq]
      calc _ ≤ Cbd * (1 + ‖w‖ ^ 2) * f' w :=
            mul_le_mul_of_nonneg_right htot (hf'_pos w).le
        _ = Cbd * (f' w + ‖w‖ ^ 2 * f' w) := by ring
    · have hχt := tendsto_radialCutoff w
      have hdt : ∀ k : Fin 3, Tendsto
          (fun n : ℕ => fderiv ℝ (radialCutoff ((n : ℝ) + 1)) w (EuclideanSpace.single k 1))
          atTop (nhds 0) := fun k => tendsto_const_nhds.congr' (by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖w‖] with n hn
        exact (partial_radialCutoff_eq_zero_of_lt (by positivity) k (by linarith only [hn])).symm)
      simpa using (((((hχt.const_mul _).sub (hχt.const_mul _)).add
        ((hdt j).const_mul _)).sub ((hdt i).const_mul _)).sub (hχt.const_mul _)).mul_const (f' w)
  -- Re-index the sequence through maxwell_cutoff_ibp_eq
  have hlim_eq : ∫ w : V3, (
      ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j -
      ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i -
      ((v j - u j) - (w j - u j))) * f' w =
      -m * lam i * g' v j - m * (v j - u j) := by
    have hi_lin : Integrable fun w : V3 => (w i - u i) * f' w :=
      ((integrable_coord_mul (fun w => (hf'_pos w).le) hf'_int hE' i).sub
        (hf'_int.const_mul (u i))).congr (ae_of_all _ fun w => by dsimp only [Pi.sub_apply]; ring)
    have hj_lin : Integrable fun w : V3 => (w j - u j) * f' w :=
      ((integrable_coord_mul (fun w => (hf'_pos w).le) hf'_int hE' j).sub
        (hf'_int.const_mul (u j))).congr (ae_of_all _ fun w => by dsimp only [Pi.sub_apply]; ring)
    have hi_sq : Integrable fun w : V3 => (w i - u i) ^ 2 * f' w := by
      simpa [sq] using integrable_centered_prod (fun w => (hf'_pos w).le) hf'_int hE' u i i
    have hi_off : Integrable fun w : V3 => (w i - u i) * (w j - u j) * f' w :=
      integrable_centered_prod (fun w => (hf'_pos w).le) hf'_int hE' u i j
    have hrew : (fun w : V3 => (
        ((v i - u i) * (w i - u i) - (w i - u i) ^ 2) * g' v j -
        ((v j - u j) * (w i - u i) - (w i - u i) * (w j - u j)) * g' v i -
        ((v j - u j) - (w j - u j))) * f' w) =
      fun w : V3 =>
        ((v i - u i) * ((w i - u i) * f' w) - (w i - u i) ^ 2 * f' w) * g' v j -
        ((v j - u j) * ((w i - u i) * f' w) - (w i - u i) * (w j - u j) * f' w) * g' v i -
        ((v j - u j) * f' w - (w j - u j) * f' w) := by ext w; ring
    rw [hrew,
      integral_sub
        (f := fun w => ((v i - u i) * ((w i - u i) * f' w) - (w i - u i) ^ 2 * f' w) * g' v j -
          ((v j - u j) * ((w i - u i) * f' w) - (w i - u i) * (w j - u j) * f' w) * g' v i)
        (g := fun w => (v j - u j) * f' w - (w j - u j) * f' w)
        ((((hi_lin.const_mul _).sub hi_sq).mul_const _).sub
          (((hi_lin.const_mul _).sub hi_off).mul_const _)) ((hf'_int.const_mul _).sub hj_lin),
      integral_sub
        (f := fun w => ((v i - u i) * ((w i - u i) * f' w) - (w i - u i) ^ 2 * f' w) * g' v j)
        (g := fun w => ((v j - u j) * ((w i - u i) * f' w) - (w i - u i) * (w j - u j) * f' w) * g' v i)
        (((hi_lin.const_mul _).sub hi_sq).mul_const _)
        (((hi_lin.const_mul _).sub hi_off).mul_const _),
      integral_mul_const, integral_mul_const,
      integral_sub (f := fun w => (v i - u i) * ((w i - u i) * f' w))
        (g := fun w => (w i - u i) ^ 2 * f' w) (hi_lin.const_mul _) hi_sq,
      integral_sub (f := fun w => (v j - u j) * ((w i - u i) * f' w))
        (g := fun w => (w i - u i) * (w j - u j) * f' w) (hi_lin.const_mul _) hi_off,
      integral_sub (f := fun w => (v j - u j) * f' w)
        (g := fun w => (w j - u j) * f' w) (hf'_int.const_mul _) hj_lin,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hmean_zero i, hmean_zero j, hdiag i, hcov_off i j hij, show (∫ w, f' w) = m from hmass']
    ring
  rw [hlim_eq] at ht
  exact ht

/-- Pointwise radial-cutoff Cauchy–Schwarz bound for a Maxwell-molecule cross component. -/
private lemma maxwell_pt_cs {f' : V3 → ℝ} {u : V3} {m : ℝ} {lam : Fin 3 → ℝ}
    {i j : Fin 3}
    (hf'_c1 : ContDiff ℝ 1 f') (hf'_pos : ∀ w, 0 < f' w)
    (hf'_int : Integrable f') (hE' : Integrable fun w : V3 => ‖w‖ ^ 2 * f' w)
    (hmass' : mass f' = m)
    (hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - u k) * f' w = 0)
    (hdiag : ∀ k : Fin 3, ∫ w : V3, (w k - u k) ^ 2 * f' w = m * lam k)
    (hcov_off : ∀ a b : Fin 3, a ≠ b → ∫ w : V3, (w a - u a) * (w b - u b) * f' w = 0)
    (hij : i ≠ j)
    (v : V3)
    (hqint : Integrable (fun w : V3 =>
      f' w * crossComp (v - w)
        (gradient (fun z => Real.log (f' z)) v - gradient (fun z => Real.log (f' z)) w) i j ^ 2)) :
    (-m * lam i * gradient (fun z => Real.log (f' z)) v j - m * (v j - u j)) ^ 2 ≤
      m * lam i * ∫ w : V3, f' w * crossComp (v - w)
        (gradient (fun z => Real.log (f' z)) v - gradient (fun z => Real.log (f' z)) w) i j ^ 2 := by
  let g' : V3 → V3 := gradient (fun z => Real.log (f' z))
  have hlogc := continuous_gradient_log hf'_c1 hf'_pos
  set B := ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun w => mul_nonneg (hf'_pos w).le (sq_nonneg _)
  let Aseq : ℕ → ℝ := fun n =>
    ∫ w : V3, f' w * radialCutoff ((n : ℝ) + 1) w * (w i - u i) *
      crossComp (v - w) (g' v - g' w) i j
  have hA_le : ∀ n : ℕ, Aseq n ^ 2 ≤ m * lam i * B := by
    intro n
    let χ : V3 → ℝ := radialCutoff ((n : ℝ) + 1)
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq_orig : Integrable fun w : V3 => (w i - u i) ^ 2 * f' w := by
      simpa [sq] using integrable_centered_prod (fun w => (hf'_pos w).le) hf'_int hE' u i i
    have hsq_n : Integrable fun w : V3 => f' w * (χ w * (w i - u i)) ^ 2 := by
      refine hsq_orig.mono'
        (hf'_c1.continuous.mul (((isC1TestOn_radialCutoff hR).1.continuous.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const)).pow 2)).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf'_pos w).le (sq_nonneg _))]
      have hχ0 := radialCutoff_nonneg ((n : ℝ) + 1) w
      have hχ1 := radialCutoff_le_one ((n : ℝ) + 1) w
      have hχsq : χ w ^ 2 ≤ 1 := by nlinarith only [hχ0, hχ1]
      calc f' w * (χ w * (w i - u i)) ^ 2
          = χ w ^ 2 * ((w i - u i) ^ 2 * f' w) := by ring
        _ ≤ 1 * ((w i - u i) ^ 2 * f' w) :=
            mul_le_mul_of_nonneg_right hχsq (mul_nonneg (sq_nonneg _) (hf'_pos w).le)
        _ = (w i - u i) ^ 2 * f' w := one_mul _
    have hcc_cont : Continuous fun w : V3 => crossComp (v - w) (g' v - g' w) i j :=
      (continuous_crossComp_of_continuous hlogc i j).comp (continuous_const.prodMk continuous_id)
    have hprod_n : Integrable fun w : V3 => f' w * χ w * (w i - u i) *
        crossComp (v - w) (g' v - g' w) i j := by
      refine (hsq_n.add hqint).mono'
        ((((hf'_c1.continuous.mul (isC1TestOn_radialCutoff hR).1.continuous).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const)).mul
          hcc_cont)).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hf'_pos w)]
      simp only [Pi.add_apply]
      set a := |χ w| * |w i - u i|
      set b := |crossComp (v - w) (g' v - g' w) i j|
      have ham : a * b ≤ a ^ 2 + b ^ 2 := by
        have hs : 0 ≤ (a - b) ^ 2 := sq_nonneg _
        have ha : 0 ≤ a ^ 2 := sq_nonneg _
        have hb : 0 ≤ b ^ 2 := sq_nonneg _
        linarith only [hs, ha, hb]
      have ha2 : a ^ 2 = (χ w * (w i - u i)) ^ 2 := by
        simp only [a, mul_pow, sq_abs]
      have hb2 : b ^ 2 = crossComp (v - w) (g' v - g' w) i j ^ 2 := sq_abs _
      calc f' w * |χ w| * |w i - u i| * b
          = f' w * (a * b) := by simp only [a]; ring
        _ ≤ f' w * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left ham (hf'_pos w).le
        _ = f' w * (χ w * (w i - u i)) ^ 2 + f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by
            rw [ha2, hb2]; ring
    set Sn := ∫ w : V3, f' w * (χ w * (w i - u i)) ^ 2
    have hSn_le : Sn ≤ m * lam i := by
      rw [← hdiag i]
      refine integral_mono hsq_n hsq_orig fun w => ?_
      have hχ0 := radialCutoff_nonneg ((n : ℝ) + 1) w
      have hχ1 := radialCutoff_le_one ((n : ℝ) + 1) w
      have hχsq : χ w ^ 2 ≤ 1 := by nlinarith only [hχ0, hχ1]
      calc f' w * (χ w * (w i - u i)) ^ 2
          = χ w ^ 2 * ((w i - u i) ^ 2 * f' w) := by ring
        _ ≤ 1 * ((w i - u i) ^ 2 * f' w) :=
            mul_le_mul_of_nonneg_right hχsq (mul_nonneg (sq_nonneg _) (hf'_pos w).le)
        _ = (w i - u i) ^ 2 * f' w := one_mul _
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Sn + 2 * t * Aseq n + B := by
      intro t
      have hnn : 0 ≤ ∫ w : V3, f' w * (t * (χ w * (w i - u i)) +
          crossComp (v - w) (g' v - g' w) i j) ^ 2 :=
        integral_nonneg fun w => mul_nonneg (hf'_pos w).le (sq_nonneg _)
      have hexp : (fun w : V3 => f' w * (t * (χ w * (w i - u i)) +
          crossComp (v - w) (g' v - g' w) i j) ^ 2) = fun w : V3 =>
          t ^ 2 * (f' w * (χ w * (w i - u i)) ^ 2) +
            2 * t * (f' w * χ w * (w i - u i) * crossComp (v - w) (g' v - g' w) i j) +
            f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by ext w; ring
      rw [hexp,
        integral_add
          (f := fun w => t ^ 2 * (f' w * (χ w * (w i - u i)) ^ 2) +
            2 * t * (f' w * χ w * (w i - u i) * crossComp (v - w) (g' v - g' w) i j))
          (g := fun w => f' w * crossComp (v - w) (g' v - g' w) i j ^ 2)
          ((hsq_n.const_mul _).add (hprod_n.const_mul _)) hqint,
        integral_add
          (f := fun w => t ^ 2 * (f' w * (χ w * (w i - u i)) ^ 2))
          (g := fun w => 2 * t * (f' w * χ w * (w i - u i) * crossComp (v - w) (g' v - g' w) i j))
          (hsq_n.const_mul _) (hprod_n.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hdisc : Aseq n ^ 2 ≤ Sn * B := by
      by_cases hSn0 : Sn = 0
      · have hA0 : Aseq n = 0 := by
          by_contra hne
          have := hquad (-(B + 1) / (2 * Aseq n))
          rw [hSn0] at this
          have hsimp : (-(B + 1) / (2 * Aseq n)) ^ 2 * 0 +
              2 * (-(B + 1) / (2 * Aseq n)) * Aseq n + B = -1 := by
            field_simp [hne]; ring
          rw [hsimp] at this
          linarith only [this]
        simp [hA0, hSn0]
      · have hSn_pos : 0 < Sn := lt_of_le_of_ne
          (integral_nonneg fun w => mul_nonneg (hf'_pos w).le (sq_nonneg _)) (Ne.symm hSn0)
        have ht := hquad (-Aseq n / Sn)
        have := mul_le_mul_of_nonneg_left ht hSn_pos.le
        field_simp at this; linarith only [this]
    exact hdisc.trans (mul_le_mul_of_nonneg_right hSn_le hB_nn)
  have hA_lim := maxwell_cutoff_tendsto (v := v) hf'_c1 hf'_pos hf'_int hE' hmass'
    hmean_zero hdiag hcov_off hij
  exact le_of_tendsto (hA_lim.pow 2) (Eventually.of_forall hA_le)

/-- Pairwise off-diagonal lower bound for the Maxwell-molecule (`γ = 0`) Landau dissipation,
using radial cutoff Cauchy–Schwarz and integration by parts (no 4th moment required). -/
private lemma maxwell_pair_lb {f' : V3 → ℝ} {u : V3} {m : ℝ} {lam : Fin 3 → ℝ}
    {i j : Fin 3}
    (hf'_c1 : ContDiff ℝ 1 f') (hf'_pos : ∀ w, 0 < f' w)
    (hf'_int : Integrable f') (hE' : Integrable fun w : V3 => ‖w‖ ^ 2 * f' w)
    (hm_pos : 0 < m) (hmass' : mass f' = m)
    (hlam_pos : ∀ k : Fin 3, 0 < lam k)
    (hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - u k) * f' w = 0)
    (hdiag : ∀ k : Fin 3, ∫ w : V3, (w k - u k) ^ 2 * f' w = m * lam k)
    (hcov_off : ∀ a b : Fin 3, a ≠ b → ∫ w : V3, (w a - u a) * (w b - u b) * f' w = 0)
    (hIdir_int : Integrable fun v : V3 => f' v * gradient (fun z => Real.log (f' z)) v j ^ 2)
    (hvp_eq : ∫ v : V3, (v j - u j) * (f' v * gradient (fun z => Real.log (f' z)) v j) = -m)
    (hpair_dom : Integrable fun p : V3 × V3 =>
      f' p.1 * f' p.2 *
        crossComp (p.1 - p.2) (gradient (fun z => Real.log (f' z)) p.1 -
          gradient (fun z => Real.log (f' z)) p.2) i j ^ 2)
    (hij : i ≠ j) :
    m * lam i * (∫ v : V3, f' v * gradient (fun z => Real.log (f' z)) v j ^ 2) -
        2 * m ^ 2 + m ^ 2 * lam j / lam i ≤
      ∫ p : V3 × V3, f' p.1 * f' p.2 *
        crossComp (p.1 - p.2) (gradient (fun z => Real.log (f' z)) p.1 -
          gradient (fun z => Real.log (f' z)) p.2) i j ^ 2 := by
  let g' : V3 → V3 := gradient (fun z => Real.log (f' z))
  have hlogc := continuous_gradient_log hf'_c1 hf'_pos
  have hpt_cs := maxwell_pt_cs hf'_c1 hf'_pos hf'_int hE' hmass' hmean_zero hdiag hcov_off hij
  have hprod_ae := (integrable_prod_iff hpair_dom.aestronglyMeasurable).1 hpair_dom
  have hae_v : ∀ᵐ v : V3 ∂volume,
      Integrable fun w : V3 => f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by
    filter_upwards [hprod_ae.1] with v hv
    refine (hv.const_mul (f' v)⁻¹).congr (ae_of_all _ fun w => ?_)
    dsimp only [g']
    have hne : f' v ≠ 0 := (hf'_pos v).ne'; field_simp
  have hsq_int : Integrable fun v : V3 => (v j - u j) ^ 2 * f' v := by
    simpa [sq] using integrable_centered_prod (fun v => (hf'_pos v).le) hf'_int hE' u j j
  have hcr_int : Integrable fun v : V3 => (v j - u j) * (f' v * g' v j) :=
    ((hsq_int.add hIdir_int).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).mul
        (hf'_c1.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hlogc))).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf'_pos v)]
        simp only [Pi.add_apply]
        set a := |v j - u j|
        set b := |g' v j|
        have ham : a * b ≤ a ^ 2 + b ^ 2 := by
          have hs : 0 ≤ (a - b) ^ 2 := sq_nonneg _
          have ha : 0 ≤ a ^ 2 := sq_nonneg _
          have hb : 0 ≤ b ^ 2 := sq_nonneg _
          linarith only [hs, ha, hb]
        calc a * (f' v * b) = f' v * (a * b) := by ring
          _ ≤ f' v * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left ham (hf'_pos v).le
          _ = (v j - u j) ^ 2 * f' v + f' v * g' v j ^ 2 := by
              simp only [a, b, sq_abs]; ring))
  have hlhs_int : Integrable fun v : V3 =>
      m * lam i * (f' v * g' v j ^ 2) + 2 * m * ((v j - u j) * (f' v * g' v j)) +
        m / lam i * ((v j - u j) ^ 2 * f' v) :=
    ((hIdir_int.const_mul _).add (hcr_int.const_mul _)).add (hsq_int.const_mul _)
  calc m * lam i * (∫ v : V3, f' v * g' v j ^ 2) - 2 * m ^ 2 + m ^ 2 * lam j / lam i
      = ∫ v : V3, (m * lam i * (f' v * g' v j ^ 2) + 2 * m * ((v j - u j) * (f' v * g' v j)) +
          m / lam i * ((v j - u j) ^ 2 * f' v)) := by
        rw [integral_add
            (f := fun v => m * lam i * (f' v * g' v j ^ 2) + 2 * m * ((v j - u j) * (f' v * g' v j)))
            (g := fun v => m / lam i * ((v j - u j) ^ 2 * f' v))
            ((hIdir_int.const_mul _).add (hcr_int.const_mul _)) (hsq_int.const_mul _),
          integral_add
            (f := fun v => m * lam i * (f' v * g' v j ^ 2))
            (g := fun v => 2 * m * ((v j - u j) * (f' v * g' v j)))
            (hIdir_int.const_mul _) (hcr_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hvp_eq, hdiag j]
        have hne : lam i ≠ 0 := (hlam_pos i).ne'
        field_simp; ring
    _ ≤ ∫ v : V3, f' v * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by
        refine integral_mono_ae hlhs_int (hpair_dom.integral_prod_left.congr
          (ae_of_all _ fun v => by
            dsimp only; rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun w => by ring))) ?_
        filter_upwards [hae_v] with v hv
        have h1 := hpt_cs v hv
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (inv_nonneg.2 (mul_pos hm_pos (hlam_pos i)).le) (hf'_pos v).le)
        have hne_m : m ≠ 0 := hm_pos.ne'
        have hne_l : lam i ≠ 0 := (hlam_pos i).ne'
        have hlhs_eq : (m * lam i)⁻¹ * f' v * (-m * lam i * g' v j - m * (v j - u j)) ^ 2 =
            m * lam i * (f' v * g' v j ^ 2) + 2 * m * ((v j - u j) * (f' v * g' v j)) +
              m / lam i * ((v j - u j) ^ 2 * f' v) := by
          field_simp; ring
        have hrhs_eq : (m * lam i)⁻¹ * f' v *
            (m * lam i * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) =
            f' v * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by
          field_simp
        rw [hlhs_eq, hrhs_eq] at h2
        exact h2
    _ = ∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := by
        rw [show (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2) =
            ∫ v : V3, ∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 from
          integral_prod _ hpair_dom]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- **Desvillettes–Villani (2000, Part II, Theorem 1): zero-deficit coercivity for Maxwell
molecules (`γ = 0`).** For any positive `C¹` density with `M₀ ≤ mass f ≤ M₁`, `energy f ≤ E₀`,
`entropy f ≤ H₀`, and integrable dissipation density, proves both finiteness of `fisherInfo f`
and the zero-deficit inequality
`(mass f * covEigLower M₀ M₁ E₀ H₀ 0 / 2) * relativeFisherInfo f ≤ landauEntropyDissipation 0 f`.
The coefficient is not claimed optimal (sharp-constant). -/
theorem dv_maxwell_fisher_coercivity {f : V3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ v, 0 < f v)
    (hf_int : Integrable f) (hE : Integrable fun v : V3 => ‖v‖ ^ 2 * f v)
    (hH : Integrable fun v : V3 => f v * Real.log (f v))
    (hdiss : Integrable (landauDissipationDensity 0 f))
    {M₀ M₁ E₀ H₀ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hE₀ : 0 ≤ E₀)
    (hM_le : M₀ ≤ mass f) (hM_hi : mass f ≤ M₁) (hE_le : energy f ≤ E₀) (hH_le : entropy f ≤ H₀) :
    Integrable (fun v : V3 => ‖gradient f v‖ ^ 2 / f v) ∧
      2⁻¹ * mass f * covEigLower M₀ M₁ E₀ H₀ 0 * relativeFisherInfo f ≤
        landauEntropyDissipation 0 f := by
  have hm_pos : 0 < mass f := lt_of_lt_of_le hM₀ hM_le
  -- Rotate into the eigenbasis of covMatrix f
  let hHmat := covMatrix_isHermitian f
  let O : V3 ≃ₗᵢ[ℝ] V3 := hHmat.eigenvectorBasis.repr.symm
  let eO : V3 ≃ᵐ V3 := O.toHomeomorph.toMeasurableEquiv
  let eOO : V3 × V3 ≃ᵐ V3 × V3 := eO.prodCongr eO
  have hO : MeasurePreserving eO volume volume := O.measurePreserving
  have hOO : MeasurePreserving eOO volume volume := hO.prod hO
  let f' : V3 → ℝ := fun v => f (O v)
  let g' : V3 → V3 := gradient (fun v => Real.log (f' v))
  have hf'_c1 : ContDiff ℝ 1 f' := hf.comp O.toContinuousLinearMap.contDiff
  have hf'_pos : ∀ v, 0 < f' v := fun v => hpos (O v)
  have hf'_int : Integrable f' :=
    (hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hf_int
  have hE' : Integrable fun v : V3 => ‖v‖ ^ 2 * f' v :=
    ((hO.integrable_comp_emb O.toHomeomorph.measurableEmbedding).2 hE).congr
      (ae_of_all _ fun v => by
        change ‖O v‖ ^ 2 * f (O v) = ‖v‖ ^ 2 * f (O v)
        rw [O.norm_map])
  have hD'_int : Integrable (landauDissipationDensity 0 f') :=
    ((hOO.integrable_comp_emb
      (O.toHomeomorph.prodCongr O.toHomeomorph).measurableEmbedding).2 hdiss).congr
      (ae_of_all _ fun p => (landauDissipationDensity_comp_linearIsometryEquiv 0 O f p).symm)
  have hmass' : mass f' = mass f := hO.integral_comp' (g := f)
  have hmean' : meanVelocity f' = O.symm (meanVelocity f) := by
    unfold meanVelocity; rw [hmass']
    have hsm : ∫ w : V3, f (O w) • w = O.symm (∫ w : V3, f w • w) := by
      have hc := (O.symm.toContinuousLinearMap).integral_comp_comm
        (integrable_smul_id_mul (fun w => (hpos w).le) hf_int hE)
      change ∫ w : V3, f (O w) • w = O.symm.toContinuousLinearMap (∫ w : V3, f w • w)
      rw [← hc]
      rw [← hO.integral_comp' (g := fun w => O.symm.toContinuousLinearMap (f w • w))]
      exact integral_congr_ae (ae_of_all _ fun w => by
        change f (O w) • w = O.symm (f (O w) • O w)
        rw [O.symm.map_smul, O.symm_apply_apply])
    rw [hsm, O.symm.map_smul]
  have hT' : temperature f' = temperature f := by
    unfold temperature; rw [hmass', hmean']
    congr 1
    rw [← hO.integral_comp' (g := fun v => f v * ‖v - meanVelocity f‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change f (O v) * ‖v - O.symm (meanVelocity f)‖ ^ 2 = f (O v) * ‖O v - meanVelocity f‖ ^ 2
    have : ‖v - O.symm (meanVelocity f)‖ = ‖O v - meanVelocity f‖ := by
      rw [← O.norm_map, O.map_sub, O.apply_symm_apply]
    rw [this]
  have hfish' : fisherInfo f' = fisherInfo f := by
    unfold fisherInfo
    rw [← hO.integral_comp' (g := fun v => ‖gradient f v‖ ^ 2 / f v)]
    exact integral_congr_ae (ae_of_all _ fun v => by
      change ‖gradient (fun z => f (O z)) v‖ ^ 2 / f (O v) = ‖gradient f (O v)‖ ^ 2 / f (O v)
      rw [gradient_comp_linearIsometryEquiv, O.symm.norm_map])
  have hD' : landauEntropyDissipation 0 f' = landauEntropyDissipation 0 f := by
    unfold landauEntropyDissipation; congr 1
    rw [← hOO.integral_comp' (g := landauDissipationDensity 0 f)]
    exact integral_congr_ae (ae_of_all _ fun p =>
      landauDissipationDensity_comp_linearIsometryEquiv 0 O f p)
  set m := mass f
  set u := meanVelocity f'
  set lam : Fin 3 → ℝ := hHmat.eigenvalues
  set cΘ := covEigLower M₀ M₁ E₀ H₀ 0
  have hcΘ_pos : 0 < cΘ := covEigLower_pos hM₀ hM₁
  have hlam_lo : ∀ k : Fin 3, cΘ ≤ lam k := fun k => by
    have heq_f : (fun w : V3 => (1 + ‖w‖ ^ 2) ^ (0 : ℝ) * f w) = f := by ext w; simp
    have := covMatrix_eigenvalue_ge (α := 0) le_rfl (fun w => (hpos w).le) hf_int hE hH
      hM₀ hM₁ hE₀ hM_le hM_hi hE_le hH_le (by rwa [heq_f]) k
    simpa [heq_f] using this
  have hlam_pos : ∀ k : Fin 3, 0 < lam k := fun k => lt_of_lt_of_le hcΘ_pos (hlam_lo k)
  have hdiag : ∀ k : Fin 3, ∫ w : V3, (w k - u k) ^ 2 * f' w = m * lam k := fun k =>
    covMatrix_diag_comp_eigenvectorBasis f (fun w => (hpos w).le) hf_int hE hm_pos k
  have hcov_off : ∀ i j : Fin 3, i ≠ j →
      ∫ w : V3, (w i - u i) * (w j - u j) * f' w = 0 := fun i j hij =>
    covMatrix_comp_eigenvectorBasis f (fun w => (hpos w).le) hf_int hE hm_pos i j hij
  have hsum_lam : lam 0 + lam 1 + lam 2 = 3 * temperature f := by
    have hvar_int : Integrable fun w : V3 => f' w * ‖w - u‖ ^ 2 := by
      refine ((hf'_int.add hE').const_mul (2 + 2 * ‖u‖ ^ 2)).mono'
        (hf'_c1.continuous.mul ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf'_pos w).le (sq_nonneg _))]
      have htr : ‖w - u‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w u) 2
        nlinarith [sq_nonneg (‖w‖ - ‖u‖), sq_nonneg ‖w‖, sq_nonneg ‖u‖]
      simp only [Pi.add_apply]; nlinarith [hf'_pos w]
    have hvar : ∫ w : V3, f' w * ‖w - u‖ ^ 2 = m * (lam 0 + lam 1 + lam 2) := by
      have hi_sq : ∀ k : Fin 3, Integrable fun w : V3 => (w k - u k) ^ 2 * f' w := fun k => by
        simpa [sq] using integrable_centered_prod (fun w => (hf'_pos w).le) hf'_int hE' u k k
      have hfun : (fun w : V3 => f' w * ‖w - u‖ ^ 2) = fun w : V3 =>
          (w 0 - u 0) ^ 2 * f' w + (w 1 - u 1) ^ 2 * f' w + (w 2 - u 2) ^ 2 * f' w := by
        ext w; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp only [PiLp.sub_apply]; ring
      rw [hfun,
        integral_add (f := fun w : V3 => (w 0 - u 0) ^ 2 * f' w + (w 1 - u 1) ^ 2 * f' w)
          (g := fun w : V3 => (w 2 - u 2) ^ 2 * f' w) ((hi_sq 0).add (hi_sq 1)) (hi_sq 2),
        integral_add (f := fun w : V3 => (w 0 - u 0) ^ 2 * f' w)
          (g := fun w : V3 => (w 1 - u 1) ^ 2 * f' w) (hi_sq 0) (hi_sq 1),
        hdiag 0, hdiag 1, hdiag 2]
      ring
    have hTdef : temperature f = (3 * m)⁻¹ * ∫ w : V3, f' w * ‖w - u‖ ^ 2 := by
      rw [← hT']; simp [temperature, hmass', m, u]
    rw [hTdef, hvar]
    have hne : m ≠ 0 := hm_pos.ne'
    field_simp
  have hT_pos : 0 < temperature f := by linarith [hlam_pos 0, hlam_pos 1, hlam_pos 2, hsum_lam]
  have hT_lo : cΘ ≤ temperature f := by linarith [hlam_lo 0, hlam_lo 1, hlam_lo 2, hsum_lam]
  -- Pairwise cross-component integrability and centered zero-mean
  have hpair_dom : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 => f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 := by
    intro i j
    refine hD'_int.mono'
      (((hf'_c1.continuous.comp continuous_fst).mul (hf'_c1.continuous.comp continuous_snd)).mul
        ((continuous_crossComp_of_continuous (continuous_gradient_log hf'_c1 hf'_pos) i j).pow 2)
        |>.aestronglyMeasurable)
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_pos (hf'_pos p.1) (hf'_pos p.2)).le (sq_nonneg _))]
        unfold landauDissipationDensity
        rw [landauQuadForm_eq_norm, Real.rpow_zero, one_mul, norm_sq_mul_sub_inner_sq_eq_sum_lt]
        have hcle := crossComp_sq_le_sum_lt (p.1 - p.2) (g' p.1 - g' p.2) i j
        have hm := mul_le_mul_of_nonneg_right hcle (mul_pos (hf'_pos p.1) (hf'_pos p.2)).le
        have hcomm : ∀ a b : ℝ, a * b = b * a := mul_comm
        rw [hcomm (f' p.1 * f' p.2)]
        exact hm)
  have hmean_zero : ∀ k : Fin 3, ∫ w : V3, (w k - u k) * f' w = 0 := by
    intro k
    have hc := integrable_coord_mul (fun w => (hf'_pos w).le) hf'_int hE' k
    simp_rw [sub_mul]
    rw [integral_sub hc (hf'_int.const_mul (u k)), integral_const_mul]
    have hu : u k = m⁻¹ * ∫ w : V3, w k * f' w := by
      have hsm := integrable_smul_id_mul (fun w => (hf'_pos w).le) hf'_int hE'
      change ((mass f')⁻¹ • ∫ w : V3, f' w • w) k = _
      rw [hmass', PiLp.smul_apply, smul_eq_mul]; congr 1
      simpa [mul_comm] using ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hsm).symm
    rw [hu, show (∫ w : V3, f' w) = m from hmass']
    have hne : m ≠ 0 := hm_pos.ne'
    field_simp; ring
  -- Define directional Fisher informations I_j = ∫ f' g'_j² and prove finiteness from maxwell_pt_cs
  let Idir : Fin 3 → ℝ := fun j => ∫ v : V3, f' v * g' v j ^ 2
  have hIdir_int : ∀ j : Fin 3, Integrable fun v : V3 => f' v * g' v j ^ 2 := by
    intro j
    let i : Fin 3 := if j = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases j <;> decide
    have hprod_ae := (integrable_prod_iff (hpair_dom i j).aestronglyMeasurable).1 (hpair_dom i j)
    have hsq_int : Integrable fun v : V3 => (v j - u j) ^ 2 * f' v := by
      simpa [sq] using integrable_centered_prod (fun v => (hf'_pos v).le) hf'_int hE' u j j
    have hB_int : Integrable fun v : V3 =>
        ∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 :=
      (hpair_dom i j).integral_prod_left
    have hdom_int : Integrable fun v : V3 =>
        (2 / (m * lam i)) * (∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) +
          (2 / lam i ^ 2) * ((v j - u j) ^ 2 * f' v) :=
      (hB_int.const_mul _).add (hsq_int.const_mul _)
    refine hdom_int.mono'
      (hf'_c1.continuous.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_gradient_log hf'_c1 hf'_pos)).pow 2)).aestronglyMeasurable ?_
    filter_upwards [hprod_ae.1] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (hf'_pos v).le (sq_nonneg _))]
    have hqint : Integrable fun w : V3 => f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 :=
      (hv.const_mul (f' v)⁻¹).congr (ae_of_all _ fun w => by
        dsimp only [g']; have hne : f' v ≠ 0 := (hf'_pos v).ne'; field_simp)
    have hcs := maxwell_pt_cs hf'_c1 hf'_pos hf'_int hE' hmass' hmean_zero hdiag hcov_off hij v hqint
    have hB_eq : f' v * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 =
        ∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    have hquad : (m * lam i) ^ 2 * (g' v j) ^ 2 ≤
        2 * (-m * lam i * g' v j - m * (v j - u j)) ^ 2 + 2 * m ^ 2 * (v j - u j) ^ 2 := by
      have hs : 0 ≤ (m * lam i * g' v j + 2 * (m * (v j - u j))) ^ 2 := sq_nonneg _
      linarith only [hs]
    have hcomb : (m * lam i) ^ 2 * (f' v * g' v j ^ 2) ≤
        2 * (m * lam i) * (∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) +
          2 * m ^ 2 * ((v j - u j) ^ 2 * f' v) := by
      have h1 := mul_le_mul_of_nonneg_left hquad (hf'_pos v).le
      have h2 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hf'_pos v).le)
      rw [show 2 * f' v * (m * lam i * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) =
          2 * (m * lam i) * (f' v * ∫ w : V3, f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) by
            ring, hB_eq] at h2
      linarith only [h1, h2]
    have hc_pos : 0 < m * lam i := mul_pos hm_pos (hlam_pos i)
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 (sq_nonneg (m * lam i)))
    have hne_m : m ≠ 0 := hm_pos.ne'
    have hne_l : lam i ≠ 0 := (hlam_pos i).ne'
    have hlhs_eq : ((m * lam i) ^ 2)⁻¹ * ((m * lam i) ^ 2 * (f' v * g' v j ^ 2)) =
        f' v * g' v j ^ 2 := by field_simp
    have hrhs_eq : ((m * lam i) ^ 2)⁻¹ *
        (2 * (m * lam i) * (∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) +
          2 * m ^ 2 * ((v j - u j) ^ 2 * f' v)) =
        (2 / (m * lam i)) * (∫ w : V3, f' v * f' w * crossComp (v - w) (g' v - g' w) i j ^ 2) +
          (2 / lam i ^ 2) * ((v j - u j) ^ 2 * f' v) := by field_simp
    rw [hlhs_eq, hrhs_eq] at hdiv
    exact hdiv
  have hI'_eq : ∀ v : V3,
      f' v * g' v 0 ^ 2 + f' v * g' v 1 ^ 2 + f' v * g' v 2 ^ 2 = ‖gradient f' v‖ ^ 2 / f' v :=
    fun v => by
      have hsum : g' v 0 ^ 2 + g' v 1 ^ 2 + g' v 2 ^ 2 = ‖g' v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rw [show f' v * g' v 0 ^ 2 + f' v * g' v 1 ^ 2 + f' v * g' v 2 ^ 2 =
          f' v * (g' v 0 ^ 2 + g' v 1 ^ 2 + g' v 2 ^ 2) by ring, hsum,
        ← norm_sq_gradient_div_eq_mul_log (hf'_c1.differentiable one_ne_zero v) (hf'_pos v)]
  have hI' : Integrable fun v : V3 => ‖gradient f' v‖ ^ 2 / f' v :=
    (((hIdir_int 0).add (hIdir_int 1)).add (hIdir_int 2)).congr (ae_of_all _ hI'_eq)
  have hI : Integrable fun v : V3 => ‖gradient f v‖ ^ 2 / f v := by
    have hO_symm : MeasurePreserving eO.symm volume volume := O.symm.measurePreserving
    refine ((hO_symm.integrable_comp_emb O.symm.toHomeomorph.measurableEmbedding).2 hI').congr
      (ae_of_all _ fun v => ?_)
    change ‖gradient (fun z => f (O z)) (O.symm v)‖ ^ 2 / f (O (O.symm v)) =
      ‖gradient f v‖ ^ 2 / f v
    rw [gradient_comp_linearIsometryEquiv, O.symm.norm_map, O.apply_symm_apply]
  have hIdir_sum : Idir 0 + Idir 1 + Idir 2 = fisherInfo f := by
    rw [← hfish']
    unfold Idir fisherInfo
    rw [← integral_add (f := fun v : V3 => f' v * g' v 0 ^ 2) (g := fun v : V3 => f' v * g' v 1 ^ 2)
        (hIdir_int 0) (hIdir_int 1),
      ← integral_add (f := fun v : V3 => f' v * g' v 0 ^ 2 + f' v * g' v 1 ^ 2)
        (g := fun v : V3 => f' v * g' v 2 ^ 2) ((hIdir_int 0).add (hIdir_int 1)) (hIdir_int 2)]
    exact integral_congr_ae (ae_of_all _ hI'_eq)
  have hvp_eq : ∀ j : Fin 3, ∫ v : V3, (v j - u j) * (f' v * g' v j) = -m := by
    intro j
    have h := integral_centered_coord_mul_partial_eq_neg hf'_c1 hf'_pos hf'_int hE' hI' u j
    rw [hmass'] at h
    refine h.symm ▸ integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only [g']
    rw [partial_eq_gradient_coord (hf'_c1.differentiable one_ne_zero) j v,
      gradient_log_eq (hf'_c1.differentiable one_ne_zero v) (hf'_pos v).ne',
      PiLp.smul_apply, smul_eq_mul]
    have hne : f' v ≠ 0 := (hf'_pos v).ne'
    field_simp
  -- Cramér–Rao: Idir j ≥ m / lam j
  have hcr : ∀ j : Fin 3, m / lam j ≤ Idir j := by
    intro j
    have hsq_int : Integrable fun v : V3 => (v j - u j) ^ 2 * f' v := by
      simpa [sq] using integrable_centered_prod (fun v => (hf'_pos v).le) hf'_int hE' u j j
    have hcr_int : Integrable fun v : V3 => (v j - u j) * (f' v * g' v j) :=
      ((hsq_int.add (hIdir_int j)).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).mul
          (hf'_c1.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            (continuous_gradient_log hf'_c1 hf'_pos)))).aestronglyMeasurable
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf'_pos v)]
          simp only [Pi.add_apply]
          have := sq_nonneg (|v j - u j| - |g' v j|)
          rw [← sq_abs (v j - u j), ← sq_abs (g' v j)]
          nlinarith [hf'_pos v]))
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (m * lam j) + 2 * t * (-m) + Idir j := by
      intro t
      have hnn : 0 ≤ ∫ v : V3, f' v * (t * (v j - u j) + g' v j) ^ 2 :=
        integral_nonneg fun v => mul_nonneg (hf'_pos v).le (sq_nonneg _)
      have hexp : (fun v : V3 => f' v * (t * (v j - u j) + g' v j) ^ 2) = fun v : V3 =>
          t ^ 2 * ((v j - u j) ^ 2 * f' v) + 2 * t * ((v j - u j) * (f' v * g' v j)) +
            f' v * g' v j ^ 2 := by ext v; ring
      rw [hexp,
        integral_add
          (f := fun v : V3 => t ^ 2 * ((v j - u j) ^ 2 * f' v) + 2 * t * ((v j - u j) * (f' v * g' v j)))
          (g := fun v : V3 => f' v * g' v j ^ 2)
          ((hsq_int.const_mul _).add (hcr_int.const_mul _)) (hIdir_int j),
        integral_add
          (f := fun v : V3 => t ^ 2 * ((v j - u j) ^ 2 * f' v))
          (g := fun v : V3 => 2 * t * ((v j - u j) * (f' v * g' v j)))
          (hsq_int.const_mul _) (hcr_int.const_mul _),
        integral_const_mul, integral_const_mul, hdiag j, hvp_eq j] at hnn
      exact hnn
    have ht := hquad (1 / lam j)
    have hne : lam j ≠ 0 := (hlam_pos j).ne'
    have hcalc : (1 / lam j) ^ 2 * (m * lam j) + 2 * (1 / lam j) * (-m) + Idir j =
        Idir j - m / lam j := by field_simp [hne]; ring
    linarith only [ht, hcalc]
  -- Pairwise lower bound using radial cutoff (no 4th moment needed!)
  have hpair_lb : ∀ i j : Fin 3, i ≠ j →
      m * lam i * Idir j - 2 * m ^ 2 + m ^ 2 * lam j / lam i ≤
        ∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2 :=
    fun i j hij => maxwell_pair_lb hf'_c1 hf'_pos hf'_int hE' hm_pos hmass' hlam_pos
      hmean_zero hdiag hcov_off (hIdir_int j) (hvp_eq j) (hpair_dom i j) hij
  -- Sum over all 6 ordered pairs and apply exact algebraic identity
  have h01 := hpair_lb 0 1 (by decide)
  have h02 := hpair_lb 0 2 (by decide)
  have h10 := hpair_lb 1 0 (by decide)
  have h12 := hpair_lb 1 2 (by decide)
  have h20 := hpair_lb 2 0 (by decide)
  have h21 := hpair_lb 2 1 (by decide)
  have hsum_dom : (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 1 ^ 2) +
      (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 0 2 ^ 2) +
      (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 0 ^ 2) +
      (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 1 2 ^ 2) +
      (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 0 ^ 2) +
      (∫ p : V3 × V3, f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) 2 1 ^ 2) =
      4 * landauEntropyDissipation 0 f' := by
    let P : Fin 3 → Fin 3 → V3 × V3 → ℝ := fun i j p =>
      f' p.1 * f' p.2 * crossComp (p.1 - p.2) (g' p.1 - g' p.2) i j ^ 2
    rw [show (∫ p, P 0 1 p) + (∫ p, P 0 2 p) = ∫ p, P 0 1 p + P 0 2 p from
        (integral_add (hpair_dom 0 1) (hpair_dom 0 2)).symm,
      show (∫ p, P 0 1 p + P 0 2 p) + (∫ p, P 1 0 p) = ∫ p, P 0 1 p + P 0 2 p + P 1 0 p from
        (integral_add ((hpair_dom 0 1).add (hpair_dom 0 2)) (hpair_dom 1 0)).symm,
      show (∫ p, P 0 1 p + P 0 2 p + P 1 0 p) + (∫ p, P 1 2 p) =
          ∫ p, P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p from
        (integral_add (((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)) (hpair_dom 1 2)).symm,
      show (∫ p, P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p) + (∫ p, P 2 0 p) =
          ∫ p, P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p + P 2 0 p from
        (integral_add ((((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)).add (hpair_dom 1 2))
          (hpair_dom 2 0)).symm,
      show (∫ p, P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p + P 2 0 p) + (∫ p, P 2 1 p) =
          ∫ p, P 0 1 p + P 0 2 p + P 1 0 p + P 1 2 p + P 2 0 p + P 2 1 p from
        (integral_add (((((hpair_dom 0 1).add (hpair_dom 0 2)).add (hpair_dom 1 0)).add (hpair_dom 1 2)).add
          (hpair_dom 2 0)) (hpair_dom 2 1)).symm]
    unfold landauEntropyDissipation
    rw [show 4 * (2⁻¹ * ∫ p : V3 × V3, landauDissipationDensity 0 f' p) =
        2 * ∫ p : V3 × V3, landauDissipationDensity 0 f' p by ring, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [P]
    unfold landauDissipationDensity
    rw [landauQuadForm_eq_norm, Real.rpow_zero, one_mul, norm_sq_mul_sub_inner_sq_eq_sum_lt]
    simp only [crossComp]; ring
  have h4D : (m * (lam 1 + lam 2) * (Idir 0 - m / lam 0) +
      m * (lam 0 + lam 2) * (Idir 1 - m / lam 1) +
      m * (lam 0 + lam 1) * (Idir 2 - m / lam 2)) +
      m ^ 2 * ((lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) + (lam 1 - lam 0) ^ 2 / (lam 1 * lam 0) +
        (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) + (lam 2 - lam 0) ^ 2 / (lam 2 * lam 0) +
        (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) + (lam 2 - lam 1) ^ 2 / (lam 2 * lam 1)) ≤
      4 * landauEntropyDissipation 0 f' := by
    have h6 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h01 h02) h10) h12) h20) h21
    rw [hsum_dom] at h6
    have hl0 := (hlam_pos 0).ne'
    have hl1 := (hlam_pos 1).ne'
    have hl2 := (hlam_pos 2).ne'
    have heq : (m * (lam 1 + lam 2) * (Idir 0 - m / lam 0) +
        m * (lam 0 + lam 2) * (Idir 1 - m / lam 1) +
        m * (lam 0 + lam 1) * (Idir 2 - m / lam 2)) +
        m ^ 2 * ((lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) + (lam 1 - lam 0) ^ 2 / (lam 1 * lam 0) +
          (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) + (lam 2 - lam 0) ^ 2 / (lam 2 * lam 0) +
          (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) + (lam 2 - lam 1) ^ 2 / (lam 2 * lam 1)) =
        (m * lam 0 * Idir 1 - 2 * m ^ 2 + m ^ 2 * lam 1 / lam 0) +
        (m * lam 0 * Idir 2 - 2 * m ^ 2 + m ^ 2 * lam 2 / lam 0) +
        (m * lam 1 * Idir 0 - 2 * m ^ 2 + m ^ 2 * lam 0 / lam 1) +
        (m * lam 1 * Idir 2 - 2 * m ^ 2 + m ^ 2 * lam 2 / lam 1) +
        (m * lam 2 * Idir 0 - 2 * m ^ 2 + m ^ 2 * lam 0 / lam 2) +
        (m * lam 2 * Idir 1 - 2 * m ^ 2 + m ^ 2 * lam 1 / lam 2) := by
      field_simp; ring
    linarith only [h6, heq]
  have hharm : (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) + (lam 1 - lam 0) ^ 2 / (lam 1 * lam 0) +
      (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) + (lam 2 - lam 0) ^ 2 / (lam 2 * lam 0) +
      (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) + (lam 2 - lam 1) ^ 2 / (lam 2 * lam 1) =
      6 * temperature f * (1 / lam 0 + 1 / lam 1 + 1 / lam 2 - 3 / temperature f) := by
    have hl0 := (hlam_pos 0).ne'
    have hl1 := (hlam_pos 1).ne'
    have hl2 := (hlam_pos 2).ne'
    have hTne := hT_pos.ne'
    have hsum' : temperature f = (lam 0 + lam 1 + lam 2) / 3 := by linarith only [hsum_lam]
    rw [hsum']
    have hsne : lam 0 + lam 1 + lam 2 ≠ 0 := by
      linarith only [hlam_pos 0, hlam_pos 1, hlam_pos 2]
    field_simp; ring
  have hcr_sum : 0 ≤ 1 / lam 0 + 1 / lam 1 + 1 / lam 2 - 3 / temperature f := by
    have hl0 := hlam_pos 0
    have hl1 := hlam_pos 1
    have hl2 := hlam_pos 2
    have hnn : 0 ≤ (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) + (lam 1 - lam 0) ^ 2 / (lam 1 * lam 0) +
        (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) + (lam 2 - lam 0) ^ 2 / (lam 2 * lam 0) +
        (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) + (lam 2 - lam 1) ^ 2 / (lam 2 * lam 1) := by
      positivity
    rw [hharm] at hnn
    by_contra hneg
    push Not at hneg
    have : 6 * temperature f * (1 / lam 0 + 1 / lam 1 + 1 / lam 2 - 3 / temperature f) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hT_pos]) hneg
    linarith only [hnn, this]
  have htermA : 2 * m * cΘ * ((Idir 0 - m / lam 0) + (Idir 1 - m / lam 1) + (Idir 2 - m / lam 2)) ≤
      m * (lam 1 + lam 2) * (Idir 0 - m / lam 0) +
      m * (lam 0 + lam 2) * (Idir 1 - m / lam 1) +
      m * (lam 0 + lam 1) * (Idir 2 - m / lam 2) := by
    have t0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 2 * cΘ ≤ lam 1 + lam 2 by linarith only [hlam_lo 1, hlam_lo 2]) hm_pos.le)
      (sub_nonneg.2 (hcr 0))
    have t1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 2 * cΘ ≤ lam 0 + lam 2 by linarith only [hlam_lo 0, hlam_lo 2]) hm_pos.le)
      (sub_nonneg.2 (hcr 1))
    have t2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 2 * cΘ ≤ lam 0 + lam 1 by linarith only [hlam_lo 0, hlam_lo 1]) hm_pos.le)
      (sub_nonneg.2 (hcr 2))
    linarith only [t0, t1, t2]
  have htermB : 2 * m * cΘ * (m * (1 / lam 0 + 1 / lam 1 + 1 / lam 2 - 3 / temperature f)) ≤
      m ^ 2 * ((lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) + (lam 1 - lam 0) ^ 2 / (lam 1 * lam 0) +
        (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) + (lam 2 - lam 0) ^ 2 / (lam 2 * lam 0) +
        (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) + (lam 2 - lam 1) ^ 2 / (lam 2 * lam 1)) := by
    rw [hharm]
    have hcoeff : 2 * cΘ ≤ 6 * temperature f := by linarith only [hT_lo, hcΘ_pos]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg m)) hcr_sum
    linarith only [hmul]
  have hrel : relativeFisherInfo f =
      ((Idir 0 - m / lam 0) + (Idir 1 - m / lam 1) + (Idir 2 - m / lam 2)) +
      m * (1 / lam 0 + 1 / lam 1 + 1 / lam 2 - 3 / temperature f) := by
    unfold relativeFisherInfo
    rw [← hIdir_sum]; ring
  rw [← hD', hrel]
  exact ⟨hI, by linarith only [h4D, htermA, htermB]⟩

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
