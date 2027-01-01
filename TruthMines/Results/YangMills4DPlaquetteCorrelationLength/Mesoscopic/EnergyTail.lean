module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Window
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ColorTail
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GaussianLaw

/-!
# Transporting a curvature coupling to an energy coupling

For each row we compare the true scaled plaquette energy with a
Gaussian half squared norm in mean square. The cutoff is common to
the window. The curvature cost need only be small on average.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

variable {N : ℕ} {L b : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β : ℝ}
    {ι : Type} {p : ι → BoxPlaquette b}

private theorem energy_nonneg (U : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ energy U :=
  mul_nonneg (by positivity) (hsNormSq_nonneg _)

private theorem energy_le (hN : 1 ≤ N) (U G : Matrix (Fin N) (Fin N) ℂ)
    (h : energy U ≤ energy G) :
    (energy U - energy G) ^ 2 ≤ 2 * energy G * (1 / N * hsNormSq (U - G)) := by
  rw [sub_sq_comm]
  have hf := (scaled_hsNormSq_comparison hN U G).1
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h) hf 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (hsNormSq_nonneg _)),
    Real.sq_sqrt (mul_nonneg (by positivity) (hsNormSq_nonneg _))]
  unfold energy
  ring

private theorem energy_cut (hN : 1 ≤ N) {R K : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K)
    (U G : Matrix (Fin N) (Fin N) ℂ) :
    (energy U - energy G) ^ 2 ≤ 2 * K * (1 / N * hsNormSq (U - G)) +
      16 * R ^ 2 * Real.exp (-K / (2 * R)) * (Real.exp (energy U) + Real.exp (energy G / R)) := by
  apply cut_square hR hK (energy_nonneg U) (energy_nonneg G)
    (mul_nonneg (by positivity) (hsNormSq_nonneg _))
  rcases le_total (energy U) (energy G) with h | h
  · rw [max_eq_right h]
    exact energy_le hN U G h
  · rw [max_eq_left h, sub_sq_comm, ← hsNormSq_neg (U - G), neg_sub]
    exact energy_le hN G U h

namespace Window

variable (W : Window N L β p)

def actual (ω : W.Ω) (i : ι) := energy (W.u i ω)

def free (ω : W.Ω) := gaussianEnergies (N ^ 2 - 1) W.v (W.Z ω)

theorem actual_meas : Measurable W.actual :=
  Measurable.of_eval fun i => measurable_const.mul (measurable_hsNormSq_of_entries (W.u_meas i))

theorem free_meas : Measurable W.free := by
  apply Measurable.of_eval
  intro i
  have h : Continuous (fun z => gaussianHalfNormSq (N ^ 2 - 1)
      (colorGaussianVec (N ^ 2 - 1) (W.v i) z)) := by
    unfold gaussianHalfNormSq colorGaussianVec
    fun_prop
  exact h.measurable.comp W.mp.measurable

private theorem actual_integrable (hN : 1 ≤ N) (i : ι) :
    Integrable (fun ω => Real.exp (W.actual ω i)) W.P := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm := Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp W.actual_meas)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (2 * β))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  unfold actual energy
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
  linarith only [W.u_bound i ω]

private theorem free_exp (i : ι) (hd : 1 ≤ N ^ 2 - 1) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    let f := fun ω => Real.exp (W.free ω i / (2 * D))
    Integrable f W.P ∧ (∫ ω, f ω ∂W.P) ≤ D * majorantIntegral := by
  intro D f
  obtain ⟨hi, hle⟩ := colour_exp_bound hd (W.row_norm i)
  exact ⟨W.mp.integrable_comp_of_integrable hi, (transported_integral W.mp hi).trans_le hle⟩

theorem square_bound (hN : 2 ≤ N) (i : ι) {K H : ℝ} (hK : 0 ≤ K)
    (hH : ∀ r : Plaquette4D L, wilsonExpectation N L β
      (fun U => Real.exp (torusPlaqDefect β r U)) ≤ H) :
    let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
    let R := 2 * D
    let f := fun ω => (W.actual ω i - W.free ω i) ^ 2
    Integrable f W.P ∧ (∫ ω, f ω ∂W.P) ≤ 2 * K * W.cost i +
      16 * R ^ 2 * Real.exp (-K / (2 * R)) * (H + D * majorantIntegral) := by
  intro D R f
  have hn : 1 ≤ N := by omega
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hd : 1 ≤ N ^ 2 - 1 := by have := Nat.pow_le_pow_left hN 2; omega
  have hr : 1 ≤ R := by
    have hd' : 1 ≤ D := by unfold D; exact_mod_cast hd
    unfold R
    linarith only [hd']
  let G := fun ω => suLinearPlaquetteMap N (colorGaussianVec _ (W.v i) (W.Z ω))
  let e := fun ω => 1 / (N : ℝ) * hsNormSq (W.u i ω - G ω)
  let x := fun ω => Real.exp (W.actual ω i)
  let y := fun ω => Real.exp (W.free ω i / R)
  let c := 16 * R ^ 2 * Real.exp (-K / (2 * R))
  have hc : 0 ≤ c := by unfold c; positivity
  have he : Integrable e W.P := (integrable_matrix_difference W.mp
    (continuous_suLinearPlaquetteMap N) (hsNormSq_suLinearPlaquetteMap hn)
    (W.u_meas i) (W.u_bound i) (W.v i)).const_mul _
  have hix : Integrable x W.P := W.actual_integrable hn i
  have hx : (∫ ω, x ω ∂W.P) ≤ H := (W.law (fun v => Real.exp (v i))
    (Real.continuous_exp.comp (continuous_apply i))).trans_le (hH (onTorus L (p i)))
  obtain ⟨hiy, hy⟩ := W.free_exp i hd
  have hi : Integrable (fun ω => 2 * K * e ω + c * (x ω + y ω)) W.P :=
    (he.const_mul _).add ((hix.add hiy).const_mul _)
  have hl (ω : W.Ω) : f ω ≤ 2 * K * e ω + c * (x ω + y ω) := by
    have hg : energy (G ω) = W.free ω i := by
      unfold energy G free gaussianEnergies gaussianHalfNormSq
      rw [hsNormSq_suLinearPlaquetteMap hn]
      field_simp
    have h := energy_cut hn hr hK (W.u i ω) (G ω)
    rw [hg] at h
    exact h
  have hm : Measurable f := ((measurable_pi_apply i).comp W.actual_meas |>.sub
    ((measurable_pi_apply i).comp W.free_meas)).pow_const 2
  have hf : Integrable f W.P := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (show 0 ≤ f ω from sq_nonneg _)]
    exact hl ω)
  refine ⟨hf, (integral_mono hf hi hl).trans ?_⟩
  have ih : Integrable (fun ω => x ω + y ω) W.P := hix.add hiy
  change Integrable y W.P at hiy
  rw [integral_add (he.const_mul _) (ih.const_mul _), integral_const_mul (2 * K),
    integral_const_mul c, integral_add hix hiy]
  have hcost : (∫ ω, e ω ∂W.P) = W.cost i := by unfold e; rw [integral_const_mul]; rfl
  rw [hcost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hx hy) hc)

end Window

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
