-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeMellinSeries4

/-! # The actual primary and dual zero-mode initial Mellin integrals -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

def primaryMellinLine4 (t : ℝ) : ℂ := gaussianMellinTilde (vertical4 1 t)

def dualMellinLine4 (r : ℕ) (t : ℝ) : ℂ :=
  quarticYunGamma r (vertical4 (3/4) t)/quarticYunGamma r (1-vertical4 (3/4) t)*
    gaussianMellinTilde (vertical4 (3/4) t)

theorem primaryMellinLine4_integrable : Integrable primaryMellinLine4 := by
  have hC : Continuous primaryMellinLine4 := by
    unfold primaryMellinLine4 gaussianMellinTilde
    exact (Complex.continuous_exp.comp ((continuous_vertical4 1).pow 2)).div (continuous_vertical4 1)
      (fun t h=>by have hh := congrArg Complex.re h; norm_num [vertical4] at hh)
  apply integrable_of_gaussianTail4 _ hC (Real.exp 4) (by positivity)
  intro t ht
  have h := gaussianMellin_verticalTail4 1 1 1 t ⟨le_rfl,le_rfl⟩ ht
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) (Real.exp_pos _).le)

theorem dualMellinLine4_integrable (r : ℕ) (hr : r≤3) : Integrable (dualMellinLine4 r) := by
  have h := integrable_dualArchVertical4 r hr (y:=1) (by norm_num) (σ:=3/4) (by norm_num)
  apply h.congr
  filter_upwards with t
  unfold dualMellinLine4 dualArchComplexIntegrand4 vertical4
  norm_num

theorem primaryMellinLine4_measurable : Measurable primaryMellinLine4 := by
  unfold primaryMellinLine4 gaussianMellinTilde
  exact (Complex.continuous_exp.comp ((continuous_vertical4 1).pow 2)).measurable.div (continuous_vertical4 1).measurable

theorem dualMellinLine4_measurable (r : ℕ) : Measurable (dualMellinLine4 r) := by
  have hC : Continuous (dualMellinLine4 r) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz : 0<(vertical4 (3/4) t).re := by norm_num [vertical4]
    have hΓ := (differentiableAt_quarticYunGamma_of_re_pos r hz).continuousAt.comp (continuous_vertical4 (3/4)).continuousAt
    have hInv := ((differentiable_quarticYunGamma_inv r).continuous.comp ((continuous_const (y:=(1:ℂ))).sub (continuous_vertical4 (3/4)))).continuousAt (x:=t)
    have hG : Continuous (fun t : ℝ=>gaussianMellinTilde (vertical4 (3/4) t)) := by
      unfold gaussianMellinTilde
      exact (Complex.continuous_exp.comp ((continuous_vertical4 (3/4)).pow 2)).div (continuous_vertical4 (3/4))
        (fun u h=>by have hh := congrArg Complex.re h; norm_num [vertical4] at hh)
    unfold dualMellinLine4
    simp only [div_eq_mul_inv]
    exact (hΓ.mul hInv).mul hG.continuousAt
  exact hC.measurable

theorem primaryMellinLine4_inversion (y : ℝ) (hy : 0<y) :
    (gaussianCutoffF y:ℂ)=((2*Real.pi:ℝ):ℂ)⁻¹*
      ∫ t : ℝ,(y:ℂ)^(-vertical4 1 t)*primaryMellinLine4 t :=
  gaussianCutoffF_eq_mellinIntegral4 1 y (by norm_num) hy

theorem dualMellinLine4_inversion (r : ℕ) (hr : r≤3) (y : ℝ) (hy : 0<y) :
    dualArchKernel4 r y=((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,(y:ℂ)^(-vertical4 (3/4) t)*dualMellinLine4 r t := by
  rw [dualArchKernel4_eq_shifted r hr hy (σ:=3/4) (by norm_num)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold dualArchComplexIntegrand4 dualMellinLine4 vertical4
  ring

theorem zeroPrimaryKernel4_integrable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (ε : ℝ) (he : |ε|=1) (r : ℕ) (α m : ℝ) (hα : 0<α) (hm : 0<m) :
    Integrable (zeroPrimaryKernel4 f p k ε r α m) := by
  have hc : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  have hi := rawLogMoment4_integrable f hf p k ε he r (0+α*1) (by linarith)
  exact (logWeightedKernel4_mellinExchange (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
    (maskedOrbital4_measurable f hf ε hc r) (rawLogAtNormalized4_measurable p k ε) 0 α 1
    primaryMellinLine4 primaryMellinLine4_measurable primaryMellinLine4_integrable hi
    (fun y=>(gaussianCutoffF y:ℂ)) primaryMellinLine4_inversion m hm).1

theorem zeroDualKernel4_integrable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (ε : ℝ) (he : |ε|=1) (r : ℕ) (hr : r≤3) (α m : ℝ) (hα : α<1) (hm : 0<m) :
    Integrable (zeroDualKernel4 f p k ε r α m) := by
  have hc : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  have hi := rawLogMoment4_integrable f hf p k ε he r (-1/2+(1-α)*(3/4)) (by linarith)
  exact (logWeightedKernel4_mellinExchange (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε)
    (maskedOrbital4_measurable f hf ε hc r) (rawLogAtNormalized4_measurable p k ε)
    (-1/2) (1-α) (3/4) (dualMellinLine4 r) (dualMellinLine4_measurable r)
    (dualMellinLine4_integrable r hr) hi (dualArchKernel4 r) (dualMellinLine4_inversion r hr) m hm).1

theorem zeroKernel4_integralSplit (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k m : ℕ) (hp : p.Prime) (hm : 0<m) (ε : ℤ) (he : |(ε:ℝ)|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) :
    (∫ x : V3,smoothedAFEKernel4 f p k m ε α x)=
      (shellJacobian4 p k:ℂ)*∑ r∈Finset.range 3,
        ((∫ b : V3,zeroPrimaryKernel4 f p k ε r α m b)+(m:ℂ)*(∫ b : V3,zeroDualKernel4 f p k ε r α m b)) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  let F (b : V3) := ∑ r∈Finset.range 3,(zeroPrimaryKernel4 f p k ε r α m b+(m:ℂ)*zeroDualKernel4 f p k ε r α m b)
  have hP (r : ℕ) : Integrable (zeroPrimaryKernel4 f p k ε r α m) := zeroPrimaryKernel4_integrable f hf p k ε he r α m hα hmR
  have hD (r : ℕ) (hr : r∈Finset.range 3) : Integrable (zeroDualKernel4 f p k ε r α m) :=
    zeroDualKernel4_integrable f hf p k ε he r (by have := Finset.mem_range.mp hr; omega) α m hα' hmR
  have hI : Integrable F := integrable_finset_sum _ (fun r hr=>(hP r).add ((hD r hr).const_mul _))
  have hsMap : Integrable F (Measure.map (rescaleQuarticCoeff4 p k) volume) := by
    rw [rescaleQuarticCoeff4_map p k hp]
    exact hI.smul_measure ENNReal.ofReal_ne_top
  simp_rw [smoothedAFEKernel4_normalizedSplit f p k m hp ε α]
  change (∫ x : V3,F (rescaleQuarticCoeff4 p k x))=_
  rw [←integral_map (measurable_rescaleQuarticCoeff4 p k hp).aemeasurable hsMap.aestronglyMeasurable,
    rescaleQuarticCoeff4_map p k hp,integral_smul_measure,ENNReal.toReal_ofReal (shellJacobian4_pos p k hp).le,Complex.real_smul]
  congr 1
  unfold F
  have hFint (r : ℕ) (hr : r∈Finset.range 3) : Integrable (fun b : V3=>zeroPrimaryKernel4 f p k ε r α m b+(m:ℂ)*zeroDualKernel4 f p k ε r α m b) := (hP r).add ((hD r hr).const_mul _)
  rw [integral_finsetSum _ hFint]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_add (hP r) ((hD r hr).const_mul _),integral_const_mul]

end TruthMines.Results.GL4BeyondEndoscopy
