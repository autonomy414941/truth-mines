module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar

/-!
# A volume-uniform exponential moment for one scaled plaquette

On an all-even torus the four-axis chessboard inequality reduces the
moment to the free energy per site. Restricting every link to a ball
of radius 1/β suffices for the polynomial bound used below.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.LinearAlgebra
open MeasureTheory Filter
open scoped Topology Matrix

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private def ball (N : ℕ) (r : ℝ) : Set (SUN N) :=
  {U | hsNormSq (U.val - 1) ≤ r ^ 2}

private theorem measurable_ball (N : ℕ) (r : ℝ) : MeasurableSet (ball N r) := by
  have hc : Continuous fun U : SUN N => hsNormSq (U.val - 1) := by
    unfold hsNormSq
    simp only [Matrix.sub_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have he : Continuous (fun U : SUN N => U.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (he.sub continuous_const).norm.pow _
  exact measurableSet_le hc.measurable measurable_const

private theorem action_control (hN : 2 ≤ N) {β : ℝ} (hβ : 1 ≤ β)
    {U : GaugeConfig N L} (hu : ∀ e, U e ∈ ball N β⁻¹) :
    wilsonAction β U ≤ 128 * (Fintype.card (Site4D L) : ℝ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ' : 0 < β := by linarith
  have hs (p : Plaquette4D L) :
      β * (1 - (plaquetteHolonomy U p).val.trace.re / N) ≤ 8 := by
    have h (e : Link4D L) : hsNormSq ((U e).val - 1) ≤ β⁻¹ ^ 2 := hu e
    have h4 := hsNormSq_fourLink_holonomy_sub_one_le
      (h (p.val.1, p.val.2.1)) (h (shiftSite p.val.1 p.val.2.1, p.val.2.2))
      (h (shiftSite p.val.1 p.val.2.2, p.val.2.1)) (h (p.val.1, p.val.2.2))
    have ha : hsNormSq ((plaquetteHolonomy U p).val - 1) ≤ 16 * β⁻¹ ^ 2 := by
      simpa only [plaquetteHolonomy] using h4
    rw [unitary_hsNormSq_sub_one_eq_two_mul_defect
      (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).property).1] at ha
    have hb : 1 - (plaquetteHolonomy U p).val.trace.re / N ≤ 8 * β⁻¹ ^ 2 := by
      rw [sub_div' (by linarith : (N : ℝ) ≠ 0), div_le_iff₀ (by linarith : (0 : ℝ) < N)]
      nlinarith [mul_le_mul_of_nonneg_right hN' (sq_nonneg (β⁻¹))]
    refine (mul_le_mul_of_nonneg_left hb hβ'.le).trans ?_
    rw [show β * (8 * β⁻¹ ^ 2) = 8 * β⁻¹ by field_simp]
    exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hβ)
  have hc : Fintype.card (Plaquette4D L) ≤ Fintype.card (Site4D L) * 16 := by
    apply le_trans (Fintype.card_le_of_injective _ (@Subtype.val_injective _ fun p :
      Site4D L × Fin 4 × Fin 4 => p.2.1 < p.2.2))
    simp [Fintype.card_prod]
  unfold wilsonAction
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun p _ => hs p)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [show (Fintype.card (Plaquette4D L) : ℝ) ≤ Fintype.card (Site4D L) * 16 by
    exact_mod_cast hc]

private theorem inverse_partition (hN : 2 ≤ N) {β c : ℝ} (hβ : 1 ≤ β) (hc : 0 < c)
    (hball : c * β⁻¹ ^ (N ^ 2 - 1) ≤ (sunHaar N).real (ball N β⁻¹)) :
    (partitionFunction N L β)⁻¹ ≤
      (Real.exp 128 * (c⁻¹) ^ 4 * β ^ (4 * (N ^ 2 - 1))) ^ Fintype.card (Site4D L) := by
  let S : Set (GaugeConfig N L) := Set.univ.pi (fun _ => ball N β⁻¹)
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurable_ball _ _
  let V := Fintype.card (Site4D L)
  let k := Real.exp (-(128 * (V : ℝ)))
  have hk : 0 < k := Real.exp_pos _
  have hZ : k * (configHaar N L).real S ≤ partitionFunction N L β := by
    have hi : Integrable (S.indicator (fun _ => k)) (configHaar N L) :=
      (integrable_const k).indicator hm
    have hw : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
    apply integral_mono hi hw
    intro U
    by_cases hu : U ∈ S
    · rw [Set.indicator_of_mem hu]
      exact Real.exp_le_exp.mpr (neg_le_neg (action_control hN hβ fun e => hu e (Set.mem_univ _)))
    · rw [Set.indicator_of_notMem hu]
      exact (boltzmannWeight_pos _ _).le
  have hS : (configHaar N L).real S = ((sunHaar N).real (ball N β⁻¹)) ^ (V * 4) := by
    unfold Measure.real configHaar S
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
    simp [Link4D, Fintype.card_prod, V]
  rw [hS] at hZ
  have hβ' : 0 < β := by linarith
  have hZ' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hball (V * 4))
    hk.le).trans hZ
  refine (inv_anti₀ (by positivity) hZ').trans (le_of_eq ?_)
  change (Real.exp (-(128 * (V : ℝ))) * (c * β⁻¹ ^ (N ^ 2 - 1)) ^ (V * 4))⁻¹ =
    (Real.exp 128 * (c⁻¹) ^ 4 * β ^ (4 * (N ^ 2 - 1))) ^ V
  rw [Real.exp_neg, mul_inv, inv_inv, mul_comm (128 : ℝ), Real.exp_nat_mul,
    ← inv_pow, mul_inv, ← inv_pow, inv_inv, Nat.mul_comm V, pow_mul, mul_pow, mul_pow,
    Nat.mul_comm 4 (N ^ 2 - 1), pow_mul, ← mul_pow, ← mul_pow]
  ring

/-- Product form for arbitrary subsets at fixed orientation. -/
theorem exponential_products (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)],
      (∀ i, Even (L i)) → (∀ i, 4 ≤ L i) → ∀ μ ν : Fin 4, ∀ h : μ < ν, ∀ S : Finset (Site4D L),
      wilsonExpectation N L β (fun U => ∏ x ∈ S, Real.exp
        (β * (1 - (plaquetteHolonomy U ⟨(x, μ, ν), h⟩).val.trace.re / N))) ≤
        (C * β ^ (4 * (N ^ 2 - 1))) ^ S.card := by
  obtain ⟨ρ, c, hρ, hc, hb⟩ := sunHaar_hsNormSq_ball_ge hN
  refine ⟨Real.exp 128 * (c⁻¹) ^ 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ρ⁻¹] with β hβ hβρ
  intro L hL heven h4 μ ν h S
  have hβ' : 0 < β := by linarith
  have hsmall : β⁻¹ ≤ ρ := (inv_le_comm₀ hβ' hρ).mpr hβρ
  have hZ := inverse_partition (L := L) hN hβ hc (hb (inv_pos.mpr hβ') hsmall)
  have hp := wilsonExpectation_prod_exp_orientedPlaquetteDefect_pow_le
    (by omega : 1 ≤ N) L μ ν h heven (fun i _ _ => h4 i) hβ'.le S
  apply le_of_pow_le_pow_left₀ (Fintype.card_pos_iff.mpr ⟨(0 : Site4D L)⟩).ne' (by positivity)
  refine (hp.trans (pow_le_pow_left₀ (inv_nonneg.mpr (partitionFunction_pos N L β).le)
    hZ S.card)).trans_eq ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm S.card (Fintype.card (Site4D L))]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
