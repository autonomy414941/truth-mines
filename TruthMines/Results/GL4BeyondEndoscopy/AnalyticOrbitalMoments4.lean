-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.NormalizedOrbitalMoment4
public import TruthMines.Results.GL4BeyondEndoscopy.WeightedLaplace4

/-! # Holomorphic actual discriminant moments throughout the optimal open strip -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

def maskedOrbital4 (f : RealGL4→ℂ) (ε : ℝ) (r : ℕ) (b : V3) : ℂ :=
  if quarticRealSignatureR2 b ε=r ∧ quarticDiscPoly b ε≠0 then archNormalizedOrbital4 f ε b else 0

def logDisc4 (ε : ℝ) (b : V3) : ℝ := Real.log |quarticDiscPoly b ε|

theorem maskedOrbital4_measurable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (ε : ℝ)
    (he : ε≠0) (r : ℕ) : Measurable (maskedOrbital4 f ε r) := by
  unfold maskedOrbital4
  exact (normalizedOrbital_measurable4 f (admissibleArchTest4_continuous f hf).measurable ε he).ite
    (((measurable_quarticRealSignature4 ε he) (measurableSet_singleton r)).inter
      (((continuous_quarticDiscriminant4 ε).measurable (measurableSet_singleton 0)).compl)) measurable_const

theorem logDisc4_measurable (ε : ℝ) : Measurable (logDisc4 ε) :=
  Real.measurable_log.comp (continuous_quarticDiscriminant4 ε).abs.measurable

theorem archDiscMoment_integrand_eq_laplace4 (f : RealGL4→ℂ) (ε : ℝ) (r : ℕ) (w : ℂ) (b : V3) :
    weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (logDisc4 ε) w b =
      if quarticRealSignatureR2 b ε=r ∧ quarticDiscPoly b ε≠0 then
        archNormalizedOrbital4 f ε b * ((|quarticDiscPoly b ε|:ℝ):ℂ)^w else 0 := by
  unfold weightedLaplaceIntegrand4 maskedOrbital4 logDisc4
  split_ifs with h
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mpr h.2).ne'),
      ←Complex.ofReal_log (abs_nonneg _),mul_comm w]
  · simp

theorem archDiscMomentBySig4_eq_laplace (f : RealGL4→ℂ) (ε : ℝ) (r : ℕ) (w : ℂ) :
    archDiscMomentBySig4 f ε r w=∫ b,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (logDisc4 ε) w b := by
  simp only [archDiscMomentBySig4,archDiscMoment_integrand_eq_laplace4]

theorem maskedOrbitalMoment4_integrable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) (r : ℕ) (a : ℝ) (ha : -(3:ℝ)/4<a) :
    Integrable (fun b : V3=>‖maskedOrbital4 f ε r b‖*Real.exp (a*logDisc4 ε b)) := by
  have h := (archDiscMoment_integrable4 f hf ε he r (a:ℂ) (by exact ha)).norm
  simpa only [←archDiscMoment_integrand_eq_laplace4,norm_weightedLaplaceIntegrand4,Complex.ofReal_re] using h

theorem archDiscMomentBySig4_differentiableOn (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) (r : ℕ) :
    DifferentiableOn ℂ (archDiscMomentBySig4 f ε r) {w | -(3:ℝ)/4<w.re} := by
  intro w hw
  have hc : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  let δ := (w.re+3/4)/4
  change -(3:ℝ)/4<w.re at hw
  have hδ : 0<δ := by dsimp [δ]; linarith
  rw [show archDiscMomentBySig4 f ε r=(fun w=>∫ x,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (logDisc4 ε) w x) from funext (archDiscMomentBySig4_eq_laplace f ε r)]
  apply DifferentiableAt.differentiableWithinAt
  exact weightedLaplace4_differentiableAt (μ:=volume) (maskedOrbital4 f ε r) (logDisc4 ε)
    (maskedOrbital4_measurable f hf ε hc r) (logDisc4_measurable ε) w δ hδ
    (maskedOrbitalMoment4_integrable f hf ε he r _ hw)
    (maskedOrbitalMoment4_integrable f hf ε he r _ (by dsimp [δ]; linarith))
    (maskedOrbitalMoment4_integrable f hf ε he r _ (by dsimp [δ]; linarith))

theorem archDiscMomentBySig4_stripBound (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (he : |ε|=1) (r : ℕ) (a b : ℝ) (ha : -(3:ℝ)/4<a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ w : ℂ,a≤w.re→w.re≤b→‖archDiscMomentBySig4 f ε r w‖≤C := by
  let F (s : ℝ) (x : V3) := ‖maskedOrbital4 f ε r x‖*Real.exp (s*logDisc4 ε x)
  have hI (s : ℝ) (hs : -(3:ℝ)/4<s) : Integrable (F s) := maskedOrbitalMoment4_integrable f hf ε he r s hs
  have h₁ := hI a ha
  have h₂ := hI b (ha.trans_le hab)
  let C := 1+∫ x,F a x+F b x
  have hPos : 0≤∫ x,F a x+F b x := integral_nonneg fun x=>by unfold F; positivity
  refine ⟨C,by dsimp [C]; linarith,fun w hwa hwb=>?_⟩
  rw [archDiscMomentBySig4_eq_laplace]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_weightedLaplaceIntegrand4]
  change (∫ x,F w.re x)≤C
  apply (integral_mono (hI w.re (ha.trans_le hwa)) (h₁.add h₂) _).trans
    (show (∫ x,F a x+F b x)≤C from by dsimp [C]; linarith)
  intro x
  unfold F
  rw [Pi.add_apply,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_total 0 (logDisc4 ε x) with h|h
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwb h))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hwa h)) (Real.exp_pos _).le

theorem archDiscMomentTotal4_eq_signatureSum (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (w : ℂ) (hw : -(3:ℝ)/4<w.re) :
    archDiscMomentTotal4 f w=∑ r∈Finset.range 3,∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r w := by
  rw [Finset.sum_comm]
  unfold archDiscMomentTotal4 archDiscMomentBySig4
  apply Finset.sum_congr rfl
  intro ε he
  have he' : |ε|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
  rw [←integral_finset_sum _ (fun r hr=>archDiscMoment_integrable4 f hf ε he' r w hw)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hd : quarticDiscPoly x ε=0
  · simp [hd]
  have hsig : quarticRealSignatureR2 x ε∈Finset.range 3 := Finset.mem_range.mpr (by have h:=quarticRealSignatureR2_le4 x ε; omega)
  simp only [hd,ne_eq,not_false_eq_true,and_true,ite_true]
  rw [Finset.sum_eq_single (quarticRealSignatureR2 x ε)]
  · simp
  · intro r hr hne
    simp [Ne.symm hne]
  · simp [hsig]

theorem archDiscMomentTotal4_differentiableOn (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) :
    DifferentiableOn ℂ (archDiscMomentTotal4 f) {w | -(3:ℝ)/4<w.re} := by
  have h : EqOn (archDiscMomentTotal4 f)
      (fun w=>∑ r∈Finset.range 3,∑ ε∈({(1:ℝ),(-1:ℝ)}:Finset ℝ),archDiscMomentBySig4 f ε r w)
      {w | -(3:ℝ)/4<w.re} := fun w hw=>archDiscMomentTotal4_eq_signatureSum f hf w hw
  apply DifferentiableOn.congr _ h
  apply DifferentiableOn.fun_sum
  intro r hr
  apply DifferentiableOn.fun_sum
  intro ε he
  have he' : |ε|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
  exact archDiscMomentBySig4_differentiableOn f hf ε he' r

end TruthMines.Results.GL4BeyondEndoscopy
