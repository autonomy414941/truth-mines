/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianCongruence
public import TruthMines.Core.Probability.FreeProbability.HermitianGamma
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # Complex matrix-variate type-I beta and the beta-gamma independence theorem -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder MatrixOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {N : ℕ}

def betaMatrixWeight (a b : ℝ) (Z : Matrix (Fin N) (Fin N) ℂ) : ℝ := by
  classical
  exact if Z.PosDef ∧ (1-Z).PosDef then Z.det.re^(a-1) * (1-Z).det.re^(b-1) else 0

theorem betaMatrixWeight_measurable (a b : ℝ) :
    Measurable (betaMatrixWeight (N:=N) a b) := by
  classical
  unfold betaMatrixWeight
  apply Measurable.ite ((measurableSet_posDef N).inter ((measurableSet_posDef N).preimage (by fun_prop)))
  · fun_prop
  · exact measurable_const

theorem betaMatrixWeight_nonneg (a b : ℝ) (Z : Matrix (Fin N) (Fin N) ℂ) : 0≤betaMatrixWeight a b Z := by
  classical
  unfold betaMatrixWeight
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg (Complex.pos_iff.mp h.1.det_pos).1.le _)
      (Real.rpow_nonneg (Complex.pos_iff.mp h.2.det_pos).1.le _)
  · exact le_rfl

def betaMatrixUnnormalizedLaw (a b : ℝ) (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (hermitianVolume N).withDensity (fun Z=>ENNReal.ofReal (betaMatrixWeight a b Z))

def betaSplit (p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ :=
  (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1,CFC.sqrt p.1 * (1-p.2) * CFC.sqrt p.1)

open scoped Matrix.Norms.L2Operator in
@[fun_prop] theorem betaSplit_measurable (N : ℕ) [NeZero N] : Measurable (betaSplit (N:=N)) := by
  unfold betaSplit
  have hs : Measurable (CFC.sqrt : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := CFC.measurable_sqrt
  fun_prop

private theorem sqrt_congruence_posDef_iff (S Z : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    (CFC.sqrt S*Z*CFC.sqrt S).PosDef ↔ Z.PosDef := by
  let C:=CFC.sqrt S
  have hC : C.PosDef := matrix_sqrt_posDef S hS
  have hh : star C=C := hC.1
  have he := hC.isUnit.posDef_star_right_conjugate_iff (x:=Z)
  simpa [hh,C] using he

private theorem det_sqrt_congruence_re (S Z : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    (CFC.sqrt S*Z*CFC.sqrt S).det.re=S.det.re*Z.det.re := by
  have hs : 0≤S := hS.posSemidef.nonneg
  have hd : (CFC.sqrt S).det*(CFC.sqrt S).det=S.det := by
    rw [← Matrix.det_mul,CFC.sqrt_mul_sqrt_self S hs]
  have hz : S.det.im=0 := (Complex.pos_iff.mp hS.det_pos).2.symm
  rw [Matrix.det_mul,Matrix.det_mul,show (CFC.sqrt S).det*Z.det*(CFC.sqrt S).det=
    ((CFC.sqrt S).det*(CFC.sqrt S).det)*Z.det by ring,hd,Complex.mul_re,hz,zero_mul,sub_zero]

private theorem split_sum (S Z : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    (betaSplit (S,Z)).1+(betaSplit (S,Z)).2=S := by
  have hs := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  change CFC.sqrt S*Z*CFC.sqrt S+CFC.sqrt S*(1-Z)*CFC.sqrt S=S
  calc
    _ = CFC.sqrt S*CFC.sqrt S := by noncomm_ring
    _ = _ := hs

private theorem split_weight (a b : ℝ) (S Z : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    S.det.re^N * (gammaMatrixWeight a (betaSplit (S,Z)).1 *
      gammaMatrixWeight b (betaSplit (S,Z)).2) =
      gammaMatrixWeight (a+b+(N:ℝ)-1) S * betaMatrixWeight a b Z := by
  classical
  have hdet : 0<S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  have hp1 : (betaSplit (S,Z)).1.PosDef ↔ Z.PosDef := sqrt_congruence_posDef_iff S Z hS
  have hp2 : (betaSplit (S,Z)).2.PosDef ↔ (1-Z).PosDef := sqrt_congruence_posDef_iff S (1-Z) hS
  unfold gammaMatrixWeight betaMatrixWeight
  rw [if_pos hS]
  by_cases hZ : Z.PosDef ∧ (1-Z).PosDef
  · rw [if_pos hZ,if_pos (hp1.mpr hZ.1),if_pos (hp2.mpr hZ.2)]
    have hZ1 : 0<Z.det.re := (Complex.pos_iff.mp hZ.1.det_pos).1
    have hZ2 : 0<(1-Z).det.re := (Complex.pos_iff.mp hZ.2.det_pos).1
    change _ * (((CFC.sqrt S*Z*CFC.sqrt S).det.re ^ (a-1) * Real.exp (-(betaSplit (S,Z)).1.trace.re)) *
       ((CFC.sqrt S*(1-Z)*CFC.sqrt S).det.re ^ (b-1) * Real.exp (-(betaSplit (S,Z)).2.trace.re))) = _
    rw [det_sqrt_congruence_re S Z hS,det_sqrt_congruence_re S (1-Z) hS,
      Real.mul_rpow hdet.le hZ1.le,Real.mul_rpow hdet.le hZ2.le]
    have ht : -(betaSplit (S,Z)).1.trace.re + -(betaSplit (S,Z)).2.trace.re = -S.trace.re := by
      have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ=>X.trace.re) (split_sum S Z hS)
      simp only [Matrix.trace_add,Complex.add_re] at h
      linarith
    have hp : S.det.re^N * (S.det.re^(a-1) * S.det.re^(b-1)) =
        S.det.re^(a+b+(N:ℝ)-1-1) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hdet,← Real.rpow_add hdet]
      congr 1
      ring
    calc
      _ = (S.det.re^N * (S.det.re^(a-1)*S.det.re^(b-1))) *
        (Real.exp (-(betaSplit (S,Z)).1.trace.re)*Real.exp (-(betaSplit (S,Z)).2.trace.re)) *
        (Z.det.re^(a-1)*(1-Z).det.re^(b-1)) := by ring
      _ = _ := by rw [hp,← Real.exp_add,ht]
  · rw [if_neg hZ]
    by_cases h1 : Z.PosDef
    · have h2 : ¬(1-Z).PosDef := fun hh=>hZ ⟨h1,hh⟩
      rw [if_neg (fun hh=>h2 (hp2.mp hh)),mul_zero,mul_zero,mul_zero]
    · rw [if_neg (fun hh=>h1 (hp1.mp hh)),zero_mul,mul_zero,mul_zero]


/-- The exact unnormalized complex matrix beta-gamma change of variables,
at every positive rank and admissible real shapes. -/
theorem matrixBetaGamma_split [NeZero N] (a b : ℝ) :
    Measure.map betaSplit ((gammaMatrixUnnormalizedLaw (a+b+(N:ℝ)-1) N).prod
      (betaMatrixUnnormalizedLaw a b N)) =
      (gammaMatrixUnnormalizedLaw a N).prod (gammaMatrixUnnormalizedLaw b N) := by
  let V := hermitianVolume N
  let g : ℝ→Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun t X=>ENNReal.ofReal (gammaMatrixWeight t X)
  let w : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun Z=>ENNReal.ofReal (betaMatrixWeight a b Z)
  let c := a+b+(N:ℝ)-1
  haveI : SigmaFinite V := hermitianVolume_sigmaFinite N
  have hg (t : ℝ) : Measurable (g t) := ENNReal.measurable_ofReal.comp (measurable_gammaMatrixWeight t)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (betaMatrixWeight_measurable a b)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (betaSplit_measurable N)]
  have hgm : Measurable (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>g a p.1*g b p.2) := by fun_prop
  have hgw : Measurable (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>g c p.1*w p.2) := by fun_prop
  have hfs : Measurable (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=> f (betaSplit p)) := hf.comp (betaSplit_measurable N)
  change (∫⁻ p,f (betaSplit p) ∂(V.withDensity (g c)).prod (V.withDensity w)) =
      ∫⁻ p,f p ∂(V.withDensity (g a)).prod (V.withDensity (g b))
  rw [prod_withDensity (hg c) hw,prod_withDensity (hg a) (hg b),
    lintegral_withDensity_eq_lintegral_mul _ hgw hfs,
    lintegral_withDensity_eq_lintegral_mul _ hgm hf]
  rw [hermitianVolume_pair_shear _ (hgm.mul hf),lintegral_prod _ (hgw.mul hfs).aemeasurable]
  apply lintegral_congr
  intro S
  change (∫⁻ Z,g c S*w Z*f (betaSplit (S,Z)) ∂V) =
      ∫⁻ X,g a X*g b (S-X)*f (X,S-X) ∂V
  by_cases hS : S.PosDef
  · have hm : Measurable (fun X : Matrix (Fin N) (Fin N) ℂ=>g a X*g b (S-X)*f (X,S-X)) := by fun_prop
    rw [hermitianVolume_sqrt_congruence_lintegral S hS _ hm]
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro Z
    have he := split_sum S Z hS
    change (betaSplit (S,Z)).1+(betaSplit (S,Z)).2=S at he
    have hsub : S-(CFC.sqrt S*Z*CFC.sqrt S)=(betaSplit (S,Z)).2 := by
      change S-(betaSplit (S,Z)).1=_
      calc
        _ = ((betaSplit (S,Z)).1+(betaSplit (S,Z)).2)-(betaSplit (S,Z)).1 := congrArg (fun T=>T-(betaSplit (S,Z)).1) he.symm
        _ = _ := by abel
    rw [hsub]
    change g c S*w Z*f (betaSplit (S,Z)) =
      ENNReal.ofReal (S.det.re^N)*(g a (betaSplit (S,Z)).1*g b (betaSplit (S,Z)).2*f (betaSplit (S,Z)))
    rw [← mul_assoc]
    congr 1
    unfold g w
    rw [← ENNReal.ofReal_mul (gammaMatrixWeight_nonneg c S),
      ← ENNReal.ofReal_mul (gammaMatrixWeight_nonneg a _),
      ← ENNReal.ofReal_mul (pow_nonneg (Complex.pos_iff.mp hS.det_pos).1.le _)]
    exact congrArg ENNReal.ofReal (split_weight a b S Z hS).symm
  · have hzero : g c S=0 := by simp [g,gammaMatrixWeight,hS]
    rw [hzero]
    simp only [zero_mul,lintegral_zero]
    symm
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with X
    have hx : ¬(X.PosDef ∧ (S-X).PosDef) := by
      rintro ⟨ha,hb⟩
      have h := ha.add hb
      rw [show X+(S-X)=S by abel] at h
      exact hS h
    by_cases h1 : X.PosDef
    · have h2 : ¬(S-X).PosDef := fun hh=>hx ⟨h1,hh⟩
      simp [g,gammaMatrixWeight,h2]
    · simp [g,gammaMatrixWeight,h1]


def betaMatrixNormalizer (a b : ℝ) (N : ℕ) : ℝ :=
  gammaMatrixNormalizer a N * gammaMatrixNormalizer b N /
     gammaMatrixNormalizer (a+b+(N:ℝ)-1) N

private theorem shape_sum_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    0<a+b+(N:ℝ)-1 := by
  have hN : (1:ℝ)≤N := by exact_mod_cast (NeZero.pos N)
  linarith

theorem betaMatrixNormalizer_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    0<betaMatrixNormalizer a b N :=
  div_pos (mul_pos (gammaMatrixNormalizer_pos _ ha _) (gammaMatrixNormalizer_pos _ hb _))
    (gammaMatrixNormalizer_pos _ (shape_sum_pos a b ha hb N) _)

theorem betaMatrixUnnormalizedLaw_mass (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    betaMatrixUnnormalizedLaw a b N Set.univ=ENNReal.ofReal (betaMatrixNormalizer a b N) := by
  let c := a+b+(N:ℝ)-1
  have hc := shape_sum_pos a b ha hb N
  haveI := hermitianVolume_sigmaFinite N
  haveI : SFinite (betaMatrixUnnormalizedLaw a b N) := by unfold betaMatrixUnnormalizedLaw; infer_instance
  haveI : IsFiniteMeasure (gammaMatrixUnnormalizedLaw b N) := ⟨by rw [gammaMatrixUnnormalizedLaw_mass b hb N]; exact ENNReal.ofReal_lt_top⟩
  have h := congrArg (fun μ : Measure (Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ)=>μ Set.univ) (matrixBetaGamma_split (N:=N) a b)
  change Measure.map betaSplit ((gammaMatrixUnnormalizedLaw c N).prod (betaMatrixUnnormalizedLaw a b N)) Set.univ =
    ((gammaMatrixUnnormalizedLaw a N).prod (gammaMatrixUnnormalizedLaw b N)) Set.univ at h
  rw [Measure.map_apply (betaSplit_measurable N) MeasurableSet.univ,Set.preimage_univ,
    ← Set.univ_prod_univ,Measure.prod_prod,Measure.prod_prod,
    gammaMatrixUnnormalizedLaw_mass c hc N,gammaMatrixUnnormalizedLaw_mass a ha N,
    gammaMatrixUnnormalizedLaw_mass b hb N] at h
  have hm := gammaMatrixNormalizer_pos c hc N
  calc
    _ = (ENNReal.ofReal (gammaMatrixNormalizer c N))⁻¹ *
        (ENNReal.ofReal (gammaMatrixNormalizer c N)*betaMatrixUnnormalizedLaw a b N Set.univ) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top,one_mul]
    _ = _ := by
      rw [h,betaMatrixNormalizer,ENNReal.ofReal_div_of_pos hm,
        ENNReal.ofReal_mul (gammaMatrixNormalizer_pos a ha N).le]
      rw [div_eq_mul_inv]
      ac_rfl

theorem hermitianBeta_lintegral (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    (∫⁻ Z,ENNReal.ofReal (betaMatrixWeight a b Z) ∂hermitianVolume N)=
      ENNReal.ofReal (betaMatrixNormalizer a b N) := by
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ]
  exact betaMatrixUnnormalizedLaw_mass a b ha hb N

theorem hermitianBeta_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    Integrable (betaMatrixWeight (N:=N) a b) (hermitianVolume N) := by
  refine ⟨(betaMatrixWeight_measurable a b).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (betaMatrixWeight_nonneg a b _)]
  rw [hermitianBeta_lintegral a b ha hb N]
  exact ENNReal.ofReal_lt_top

theorem hermitianBeta_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    (∫ Z,betaMatrixWeight a b Z ∂hermitianVolume N)=betaMatrixNormalizer a b N := by
  have h := hermitianBeta_lintegral a b ha hb N
  rw [← ofReal_integral_eq_lintegral_ofReal (hermitianBeta_integrable a b ha hb N)
    (Filter.Eventually.of_forall (betaMatrixWeight_nonneg a b))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (betaMatrixWeight_nonneg a b))
    (betaMatrixNormalizer_pos a b ha hb N).le).mp h

def betaMatrixLaw (a b : ℝ) (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (ENNReal.ofReal (betaMatrixNormalizer a b N))⁻¹ • betaMatrixUnnormalizedLaw a b N

theorem betaMatrixLaw_probability (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (betaMatrixLaw a b N) := by
  constructor
  rw [betaMatrixLaw,Measure.smul_apply,betaMatrixUnnormalizedLaw_mass a b ha hb N,smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (betaMatrixNormalizer_pos a b ha hb N)) ENNReal.ofReal_ne_top]

theorem betaMatrixLaw_density (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    betaMatrixLaw a b N=(hermitianVolume N).withDensity
      (fun X=>ENNReal.ofReal (betaMatrixWeight a b X/betaMatrixNormalizer a b N)) := by
  unfold betaMatrixLaw betaMatrixUnnormalizedLaw
  have hm : Measurable (fun Z : Matrix (Fin N) (Fin N) ℂ=>ENNReal.ofReal (betaMatrixWeight a b Z)) := ENNReal.measurable_ofReal.comp (betaMatrixWeight_measurable a b)
  rw [← withDensity_smul _ hm]
  congr 1
  funext X
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_inv_of_pos (betaMatrixNormalizer_pos a b ha hb N),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (betaMatrixNormalizer_pos a b ha hb N).le)]
  congr 1
  ring

theorem betaMatrixLaw_ae_interval (a b : ℝ) (ha : 0<a) (hb : 0<b) (N : ℕ) [NeZero N] :
    ∀ᵐ Z ∂betaMatrixLaw a b N,Z.PosDef ∧ (1-Z).PosDef := by
  have hs : MeasurableSet {Z : Matrix (Fin N) (Fin N) ℂ|¬(Z.PosDef ∧ (1-Z).PosDef)} :=
    ((measurableSet_posDef N).inter ((measurableSet_posDef N).preimage (by fun_prop))).compl
  rw [ae_iff,betaMatrixLaw_density a b ha hb N,withDensity_apply _ hs]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hs] with Z h
  simp [betaMatrixWeight,show ¬(Z.PosDef ∧ (1-Z).PosDef) from h]

theorem matrixBetaGamma_split_probability [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map betaSplit ((gammaMatrixLaw (a+b+(N:ℝ)-1) N).prod (betaMatrixLaw a b N)) =
      (gammaMatrixLaw a N).prod (gammaMatrixLaw b N) := by
  let c := a+b+(N:ℝ)-1
  have hc := shape_sum_pos a b ha hb N
  haveI : IsFiniteMeasure (betaMatrixUnnormalizedLaw a b N) := ⟨by
    rw [betaMatrixUnnormalizedLaw_mass a b ha hb N]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (gammaMatrixUnnormalizedLaw b N) := ⟨by
    rw [gammaMatrixUnnormalizedLaw_mass b hb N]; exact ENNReal.ofReal_lt_top⟩
  unfold gammaMatrixLaw betaMatrixLaw
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Measure.map_smul _ (betaSplit_measurable N).aemeasurable,matrixBetaGamma_split,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  congr 1
  change (ENNReal.ofReal (gammaMatrixNormalizer c N))⁻¹ *
      (ENNReal.ofReal (betaMatrixNormalizer a b N))⁻¹ =
      (ENNReal.ofReal (gammaMatrixNormalizer a N))⁻¹ * (ENNReal.ofReal (gammaMatrixNormalizer b N))⁻¹
  rw [← ENNReal.ofReal_inv_of_pos (gammaMatrixNormalizer_pos c hc N),
    ← ENNReal.ofReal_inv_of_pos (betaMatrixNormalizer_pos a b ha hb N),
    ← ENNReal.ofReal_inv_of_pos (gammaMatrixNormalizer_pos a ha N),
    ← ENNReal.ofReal_inv_of_pos (gammaMatrixNormalizer_pos b hb N),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (gammaMatrixNormalizer_pos c hc N).le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (gammaMatrixNormalizer_pos a ha N).le)]
  congr 1
  unfold betaMatrixNormalizer
  field_simp [(gammaMatrixNormalizer_pos c hc N).ne',(gammaMatrixNormalizer_pos a ha N).ne',
    (gammaMatrixNormalizer_pos b hb N).ne'] <;> rfl


private theorem matrix_inv_measurable (N : ℕ) : Measurable (Inv.inv : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := by
  have hAdj : Measurable (Matrix.adjugate : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := by
    refine Measurable.of_eval_matrix _ (fun i j=>?_ )
    simp_rw [Matrix.adjugate_apply]
    have hR : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ=>M.updateRow j (Pi.single i 1)) := by
      refine Measurable.of_eval_matrix _ (fun r k=>?_ )
      by_cases hr : r=j
      · subst r
        simp only [Matrix.updateRow_self]
        exact measurable_const
      · simp only [Matrix.updateRow_ne hr]
        fun_prop
    exact (show Measurable (Matrix.det : Matrix (Fin N) (Fin N) ℂ→ℂ) by fun_prop).comp hR
  have he : (Inv.inv : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) = fun M=>M.det⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [he]
  fun_prop

/-- The sum and positive-Hermitian normalized ratio of two matrices.
On the positive cone the inverse is the genuine inverse square root. -/
def betaCollect (p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ :=
  let S:=p.1+p.2
  (S,(CFC.sqrt S)⁻¹*p.1*(CFC.sqrt S)⁻¹)

open scoped Matrix.Norms.L2Operator in
@[fun_prop] theorem betaCollect_measurable (N : ℕ) [NeZero N] : Measurable (betaCollect (N:=N)) := by
  unfold betaCollect
  have hs : Measurable (CFC.sqrt : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := CFC.measurable_sqrt
  have hi : Measurable (Inv.inv : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := matrix_inv_measurable N
  fun_prop

theorem betaCollect_betaSplit (S Z : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    betaCollect (betaSplit (S,Z))=(S,Z) := by
  let C:=CFC.sqrt S
  have hd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp (matrix_sqrt_posDef S hS).isUnit
  unfold betaCollect
  dsimp only
  rw [split_sum S Z hS]
  congr 1
  change C⁻¹*(C*Z*C)*C⁻¹=Z
  calc
    _ = (C⁻¹*C)*Z*(C*C⁻¹) := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd,one_mul,mul_one]

/-- The matrix beta-gamma independence theorem:
the genuine normalized ratio and sum of independent matrix gammas have
exactly the product law of the combined gamma and the type-I matrix beta. -/
theorem matrixBetaGamma_collect_probability [NeZero N] (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map betaCollect ((gammaMatrixLaw a N).prod (gammaMatrixLaw b N)) =
      (gammaMatrixLaw (a+b+(N:ℝ)-1) N).prod (betaMatrixLaw a b N) := by
  let c:=a+b+(N:ℝ)-1
  let μ:=(gammaMatrixLaw c N).prod (betaMatrixLaw a b N)
  haveI : IsProbabilityMeasure (betaMatrixLaw a b N) := betaMatrixLaw_probability a b ha hb N
  have hp : MeasurePreserving Prod.fst μ (gammaMatrixLaw c N) := measurePreserving_fst
  have hS : ∀ᵐ p ∂μ,p.1.PosDef := hp.quasiMeasurePreserving.ae
    (gammaMatrixLaw_ae_posDef c (shape_sum_pos a b ha hb N) N)
  rw [← matrixBetaGamma_split_probability a b ha hb,Measure.map_map (betaCollect_measurable N) (betaSplit_measurable N)]
  change Measure.map (betaCollect ∘ betaSplit) μ=μ
  calc
    _ = Measure.map id μ := by
      apply Measure.map_congr
      filter_upwards [hS] with p hp
      exact betaCollect_betaSplit p.1 p.2 hp
    _ = _ := Measure.map_id

theorem matrixBetaGamma_wishart [NeZero N] (α β : ℕ) :
    Measure.map betaCollect ((standardWishartLaw N (α+N)).prod (standardWishartLaw N (β+N))) =
      (standardWishartLaw N ((α+N)+(β+N))).prod
      (betaMatrixLaw ((α:ℝ)+1) ((β:ℝ)+1) N) := by
  rw [standardWishartLaw_gammaMatrixLaw,standardWishartLaw_gammaMatrixLaw,
    matrixBetaGamma_collect_probability _ _ (by positivity) (by positivity)]
  rw [show (α:ℝ)+1+((β:ℝ)+1)+(N:ℝ)-1=((α+β+N:ℕ):ℝ)+1 by push_cast; ring,
    ← standardWishartLaw_gammaMatrixLaw, show α+β+N+N=(α+N)+(β+N) by omega]
end TruthMines.Core.Probability.GaussianSpectral
