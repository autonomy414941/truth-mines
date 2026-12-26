/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVParameters
public import TruthMines.Core.Probability.FreeProbability.MorrisCircularIntegral

/-! # The circular beta Gram determinant tilt
The independent disk coordinate laws and the circular spectral laws
are exactly the respective tilts of their Haar (beta=2) laws. All
identities are checked on their genuine probability supports.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open TruthMines.Core.Probability.DirichletSimplex
attribute [local fun_prop] continuous_un1Entry

/-- Pushforward commutes with a density pulled back along the measurable map. -/
theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X→Y} (hf : Measurable f) {w : Y→ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (μ.withDensity (w∘f))=(Measure.map f μ).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf]
  change (∫⁻ a, (g∘f) a ∂μ.withDensity (w∘f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  have H : Measurable (w*g) := hw.mul hg
  exact (lintegral_map H hf).symm

/-- Exact beta normalizer at first shape one. -/
theorem beta_one_normalizer (a : ℝ) (ha : 0<a) : ProbabilityTheory.beta 1 a=1/a := by
  rw [ProbabilityTheory.beta,Real.Gamma_one,one_mul,add_comm,Real.Gamma_add_one ha.ne']
  field_simp [ha.ne',(Real.Gamma_pos_of_pos ha).ne']

private def radialTilt (s k : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1-t)^((s-1)*k))

private def diskTilt (s k : ℝ) (z : ℂ) : ℝ≥0∞ :=
  radialTilt s k (Complex.normSq z)

private theorem measurable_radialTilt (s k : ℝ) : Measurable (radialTilt s k) := by unfold radialTilt;fun_prop
private theorem measurable_diskTilt (s k : ℝ) : Measurable (diskTilt s k) :=
  (measurable_radialTilt s k).comp Complex.continuous_normSq.measurable

private theorem betaOne_tilt (s k : ℝ) (hs : 0<s) (hk : 0<k) :
    betaMeasure 1 (s*k)=ENNReal.ofReal s • (betaMeasure 1 k).withDensity (radialTilt s k) := by
  have hb : Measurable (betaPDF 1 k) := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal 1 k)
  unfold betaMeasure
  rw [← withDensity_mul _ hb (measurable_radialTilt s k),← withDensity_smul _ (hb.mul (measurable_radialTilt s k))]
  congr 1
  funext t
  change betaPDF 1 (s*k) t=ENNReal.ofReal s*(betaPDF 1 k t*radialTilt s k t)
  by_cases ht : 0<t ∧ t<1
  · rw [betaPDF_of_pos_lt_one ht.1 ht.2,betaPDF_of_pos_lt_one ht.1 ht.2,
      beta_one_normalizer (s*k) (mul_pos hs hk),beta_one_normalizer k hk]
    simp only [show (1:ℝ)-1=0 by ring,Real.rpow_zero,mul_one,one_div,inv_inv,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,radialTilt]
    have hnon : 0≤k*(1-t)^(k-1) := mul_nonneg hk.le (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    rw [← ENNReal.ofReal_mul hnon,← ENNReal.ofReal_mul hs.le]
    congr 1
    rw [show s*(k*(1-t)^(k-1)*(1-t)^((s-1)*k))=
      s*k*((1-t)^(k-1)*(1-t)^((s-1)*k)) by ring,← Real.rpow_add (sub_pos.2 ht.2)]
    congr 2
    ring
  · simp [betaPDF_eq,ht]

private theorem betaLaw_supported (a b : ℝ) :
    ∀ᵐ t ∂betaMeasure a b,0<t ∧ t<1 := by
  rw [ae_iff,show {t : ℝ | ¬(0<t ∧ t<1)}= (Set.Ioo (0:ℝ) 1)ᶜ by ext t; rfl,
    betaMeasure,withDensity_apply _ measurableSet_Ioo.compl]
  exact setLIntegral_eq_zero measurableSet_Ioo.compl (fun t ht=>by
    simp [betaPDF_eq,show ¬(0<t ∧ t<1) from ht])

private theorem diskRadius_exact {t : ℝ} (ht : 0≤t) (z : UN 1) :
    Complex.normSq ((Real.sqrt t:ℂ)*un1Entry z)=t := by
  rw [map_mul,Complex.normSq_ofReal,Real.mul_self_sqrt ht,Complex.normSq_eq_norm_sq,un1Entry_norm,one_pow,mul_one]

theorem complexDiskLaw_ae_inner (a : ℝ) :
    ∀ᵐ z ∂complexDiskLaw a,Complex.normSq z<1 := by
  unfold complexDiskLaw
  rw [ae_map_iff (by fun_prop) (isOpen_lt Complex.continuous_normSq continuous_const).measurableSet]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (betaLaw_supported 1 a)] with p hp
  rw [diskRadius_exact hp.1.le]
  exact hp.2

private theorem complexDiskLaw_tilt (s k : ℝ) (hs : 0<s) (hk : 0<k) :
    complexDiskLaw (s*k)=ENNReal.ofReal s • (complexDiskLaw k).withDensity (diskTilt s k) := by
  haveI := isProbabilityMeasureBeta zero_lt_one hk
  let μ := (betaMeasure 1 k).prod (unHaar 1)
  let F : ℝ×UN 1→ℂ := fun p=>(Real.sqrt p.1:ℂ)*un1Entry p.2
  have hF : Measurable F := by unfold F;fun_prop
  unfold complexDiskLaw
  rw [betaOne_tilt s k hs hk,Measure.prod_smul_left,prod_withDensity_left (measurable_radialTilt s k)]
  change Measure.map F (ENNReal.ofReal s • μ.withDensity (fun p=>radialTilt s k p.1))=
    ENNReal.ofReal s • (Measure.map F μ).withDensity (diskTilt s k)
  rw [Measure.map_smul _ hF.aemeasurable]
  have he : (fun p : ℝ×UN 1=>radialTilt s k p.1)=ᵐ[μ] diskTilt s k ∘ F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (betaLaw_supported 1 k)] with p hp
    change radialTilt s k p.1=radialTilt s k (Complex.normSq (F p))
    rw [diskRadius_exact hp.1.le]
  rw [withDensity_congr_ae he,map_density_comp μ hF (measurable_diskTilt s k)]

/-- The finite recurrence norm Gram product in all ranks, including
the harmless terminal exponent zero. -/
def parameterGram {n : ℕ} (a : Fin (n+1)→ℂ) : ℝ :=
  ∏ i,(1-Complex.normSq (a i))^(n-i.val)

def parameterGramTilt (s : ℝ) {n : ℕ} (a : Fin (n+1)→ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((parameterGram a)^(s-1))

theorem measurable_parameterGramTilt (s : ℝ) (n : ℕ) :
    Measurable (parameterGramTilt s (n:=n)) := by unfold parameterGramTilt parameterGram;fun_prop

private theorem parameterGram_nonneg {n : ℕ} (a : Fin (n+1)→ℂ) (ha : AdmissibleCMV a) :
    0≤parameterGram a := by
  unfold parameterGram
  apply Finset.prod_nonneg
  intro i _
  apply pow_nonneg
  by_cases hi : i.val+1<n+1
  · exact sub_nonneg.2 (ha.interior i hi).le
  · rw [ha.terminal i (by omega),sub_self]

private theorem parameterGram_cons {n : ℕ} (a : ℂ) (t : Fin (n+1)→ℂ) :
    parameterGram (Fin.cons a t)=(1-Complex.normSq a)^(n+1)*parameterGram t := by
  unfold parameterGram
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Nat.sub_zero,Fin.val_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  omega

private theorem parameterGramTilt_cons {n : ℕ} (s : ℝ) (a : ℂ) (t : Fin (n+1)→ℂ)
    (ha : Complex.normSq a<1) (ht : AdmissibleCMV t) :
    parameterGramTilt s (Fin.cons a t)=diskTilt s (n+1) a*parameterGramTilt s t := by
  unfold parameterGramTilt diskTilt radialTilt
  rw [parameterGram_cons,Real.mul_rpow (pow_nonneg (sub_nonneg.mpr ha.le) _) (parameterGram_nonneg t ht),
    ← Real.rpow_natCast_mul (sub_nonneg.mpr ha.le),mul_comm (↑(n+1):ℝ) (s-1),ENNReal.ofReal_mul (by positivity)]
  push_cast
  rfl

private theorem baseParameters_ae_admissible (n : ℕ) :
    ∀ᵐ a ∂circularCMVParameterLaw 1 n,AdmissibleCMV a := by
  rw [← haar_unitaryParameters_law n,ae_map_iff ((measurable_unitaryParameters n).subtype_coe.aemeasurable)
    (measurableSet_admissibleCMV n)]
  exact Filter.Eventually.of_forall fun U=>(unitaryParameters U).prop

theorem circularCMVParameterLaw_tilt (s : ℝ) (hs : 0<s) (n : ℕ) :
    circularCMVParameterLaw s n=ENNReal.ofReal (s^n) •
      (circularCMVParameterLaw 1 n).withDensity (parameterGramTilt s) := by
  induction n with
  | zero =>
    have he : parameterGramTilt s (n:=0)=1 := by funext a; simp [parameterGramTilt,parameterGram,Fin.prod_univ_one]
    simp [circularCMVParameterLaw,he]
  | succ n ih =>
    haveI := complexDiskLaw_probability (n+1) (by positivity)
    haveI := circularCMVParameterLaw_probability 1 zero_lt_one n
    let μ := (complexDiskLaw (n+1)).prod (circularCMVParameterLaw 1 n)
    let F : ℂ×(Fin (n+1)→ℂ)→(Fin (n+2)→ℂ) := fun p=>Fin.cons p.1 p.2
    have hF : Measurable F := by
      unfold F
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun i=>?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop
    rw [circularCMVParameterLaw,complexDiskLaw_tilt s (n+1) hs (by positivity),ih,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      prod_withDensity (μ:=complexDiskLaw (n+1)) (ν:=circularCMVParameterLaw 1 n)
        (measurable_diskTilt s (n+1)) (measurable_parameterGramTilt s n),
      circularCMVParameterLaw,one_mul]
    change Measure.map F ((ENNReal.ofReal s*ENNReal.ofReal (s^n)) •
      μ.withDensity (fun p=>diskTilt s (n+1) p.1*parameterGramTilt s p.2))=
      ENNReal.ofReal (s^(n+1)) • (Measure.map F μ).withDensity (parameterGramTilt s)
    rw [Measure.map_smul _ hF.aemeasurable,← ENNReal.ofReal_mul hs.le,
      show s*s^n=s^(n+1) by rw [pow_succ,mul_comm]]
    have he : (fun p : ℂ×(Fin (n+1)→ℂ)=>diskTilt s (n+1) p.1*parameterGramTilt s p.2)
        =ᵐ[μ] parameterGramTilt s ∘ F := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (complexDiskLaw_ae_inner (n+1)),
        Measure.quasiMeasurePreserving_snd.ae (baseParameters_ae_admissible n)] with p ha ht
      exact (parameterGramTilt_cons s p.1 p.2 ha ht).symm
    rw [withDensity_congr_ae he,map_density_comp μ hF (measurable_parameterGramTilt s (n+1))]

/-- Exact Dyson normalization for the circular beta node measure,
where s=β/2>0. -/
def circularBetaNormalizer (s : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1+(m:ℝ)*s)/Real.Gamma (1+s)^m

/-- Positivity of the finite circular beta normalizer. -/
theorem circularBetaNormalizer_pos (s : ℝ) (hs : 0<s) (m : ℕ) :
    0<circularBetaNormalizer s m := by
  unfold circularBetaNormalizer
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)

/-- Continuity of the full labeled torus Vandermonde Gram determinant. -/
theorem continuous_nodeGram (m : ℕ) :
    Continuous (fun z : FullTorus m=>Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det) := by
  have he : (fun z : FullTorus m=>Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)=
      fun z=>cueDensity m z*(m.factorial:ℝ) := by
    funext z
    rw [cueDensity,Complex.normSq_eq_norm_sq,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  exact continuous_cueDensity.mul continuous_const

def circularNodeDensity (s : ℝ) (m : ℕ) (z : FullTorus m) : ℝ≥0∞ :=
  ENNReal.ofReal ((Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^s/
    circularBetaNormalizer s m)

theorem measurable_circularNodeDensity (s : ℝ) (m : ℕ) : Measurable (circularNodeDensity s m) := by
  unfold circularNodeDensity
  exact ENNReal.measurable_ofReal.comp (((continuous_nodeGram m).measurable.pow_const s).div_const _)

/-- Actual circular beta law on the full torus, relative to the
normalized product circle Haar probabilities. -/
def circularBetaNodeLaw (s : ℝ) (m : ℕ) : Measure (FullTorus m) :=
  (fullHaar m).withDensity (circularNodeDensity s m)

theorem circularBetaNodeLaw_probability (s : ℝ) (hs : 0<s) (m : ℕ) :
    IsProbabilityMeasure (circularBetaNodeLaw s m) := by
  constructor
  rw [circularBetaNodeLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := circularBetaNormalizer_pos s hs m
  have he (z : FullTorus m) : circularNodeDensity s m z=
      (ENNReal.ofReal (circularBetaNormalizer s m))⁻¹*
        ENNReal.ofReal ((Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^s) := by
    unfold circularNodeDensity
    rw [ENNReal.ofReal_div_of_pos h,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  have hm : Measurable (fun z : FullTorus m=>ENNReal.ofReal ((Complex.normSq
      (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^s)) :=
    ENNReal.measurable_ofReal.comp ((continuous_nodeGram m).measurable.pow_const s)
  rw [lintegral_const_mul _ hm,dyson_circular_lintegral s hs m]
  change (ENNReal.ofReal (circularBetaNormalizer s m))⁻¹*ENNReal.ofReal (circularBetaNormalizer s m)=1
  exact ENNReal.inv_mul_cancel (by exact ENNReal.ofReal_ne_zero_iff.mpr h) ENNReal.ofReal_ne_top

private def nodeGramTilt (s : ℝ) {m : ℕ} (z : FullTorus m) : ℝ≥0∞ :=
  ENNReal.ofReal ((Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^(s-1))

private theorem measurable_nodeGramTilt (s : ℝ) (m : ℕ) : Measurable (nodeGramTilt s (m:=m)) := by
  unfold nodeGramTilt
  exact ENNReal.measurable_ofReal.comp ((continuous_nodeGram m).measurable.pow_const (s-1))

private theorem circularBetaNodeLaw_tilt (s : ℝ) (hs : 0<s) (m : ℕ) :
    circularBetaNodeLaw s m=
      ENNReal.ofReal ((m.factorial:ℝ)/circularBetaNormalizer s m) •
        (cueLaw m).withDensity (nodeGramTilt s) := by
  have hc := circularBetaNormalizer_pos s hs m
  have hcue : Measurable (fun z : FullTorus m=>ENNReal.ofReal (cueDensity m z)) :=
    ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable
  rw [circularBetaNodeLaw,cueLaw,← withDensity_mul _ hcue (measurable_nodeGramTilt s m),
    ← withDensity_smul _ (hcue.mul (measurable_nodeGramTilt s m))]
  congr 1
  funext z
  let q := Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det
  have hq : 0≤q := Complex.normSq_nonneg _
  have he : cueDensity m z=q/m.factorial := by simp [cueDensity,q,Complex.normSq_eq_norm_sq]
  change ENNReal.ofReal (q^s/circularBetaNormalizer s m)=
    ENNReal.ofReal ((m.factorial:ℝ)/circularBetaNormalizer s m)*
      (ENNReal.ofReal (cueDensity m z)*ENNReal.ofReal (q^(s-1)))
  rw [he,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  by_cases h0 : q=0
  · simp [h0,Real.zero_rpow hs.ne']
  · have hpos : 0<q := lt_of_le_of_ne hq (Ne.symm h0)
    have hp : q*q^(s-1)=q^s := by
      calc
        _=q^(1:ℝ)*q^(s-1) := by rw [Real.rpow_one]
        _=q^(1+(s-1)) := (Real.rpow_add hpos _ _).symm
        _=_ := by congr 1; ring
    rw [show (m.factorial:ℝ)/circularBetaNormalizer s m*(q/m.factorial*q^(s-1))=
        q*q^(s-1)/circularBetaNormalizer s m by field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),hc.ne'] <;> ring,hp]

private def simplexGramTilt (s : ℝ) {n : ℕ} (u : Fin n→ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i,fullDirichletCoordinates u i)^(s-1))

private theorem measurable_simplexGramTilt (s : ℝ) (n : ℕ) :
    Measurable (simplexGramTilt s (n:=n)) := by
  unfold simplexGramTilt
  fun_prop

private theorem fullWeights_positive {n : ℕ} (u : Fin n→ℝ) (hu : u∈openDirichletSimplex n)
    (i : Fin (n+1)) : 0<fullDirichletCoordinates u i := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa [fullDirichletCoordinates] using sub_pos.2 hu.2
  · simpa [fullDirichletCoordinates] using hu.1 j

private theorem dirichletWeight_constant {n : ℕ} (s : ℝ) (u : Fin n→ℝ)
    (hu : u∈openDirichletSimplex n) :
    dirichletWeight (fun _ : Fin (n+1)=>s) u=(∏ i,fullDirichletCoordinates u i)^(s-1) := by
  rw [← Real.finsetProd_rpow _ _ (fun i _=>(fullWeights_positive u hu i).le),Fin.prod_univ_castSucc]
  simp [dirichletWeight,fullDirichletCoordinates]

private def simplexRatio (s : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma ((m:ℝ)*s)/(Real.Gamma s^m*Real.Gamma m)

private theorem dirichletLaw_gram_tilt (s : ℝ) (hs : 0<s) (n : ℕ) :
    dirichletLaw (fun _ : Fin (n+1)=>s)=
      ENNReal.ofReal (simplexRatio s (n+1)) •
        (dirichletLaw (fun _ : Fin (n+1)=>1)).withDensity (simplexGramTilt s) := by
  have hd := measurable_dirichletPDF (fun _ : Fin (n+1)=>1)
  unfold dirichletLaw
  rw [← withDensity_mul _ hd (measurable_simplexGramTilt s n),
    ← withDensity_smul _ (hd.mul (measurable_simplexGramTilt s n))]
  congr 1
  funext u
  by_cases hu : u∈openDirichletSimplex n
  · have he₁ : dirichletWeight (fun _ : Fin (n+1)=>1) u=1 := by simp [dirichletWeight]
    have hm : 0<(n+1:ℕ) := by omega
    have hG := Real.Gamma_pos_of_pos hs
    have hM := Real.Gamma_pos_of_pos (show 0<((n+1:ℕ):ℝ) from by exact_mod_cast hm)
    have hms := Real.Gamma_pos_of_pos (show 0<((n+1:ℕ):ℝ)*s by positivity)
    simp only [dirichletPDF,Set.indicator_of_mem hu,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.prod_const,Real.Gamma_one,one_pow,div_one,mul_one,
      dirichletWeight_constant s u hu,he₁,ENNReal.ofReal_one,mul_one,
      Pi.smul_apply,Pi.mul_apply,smul_eq_mul,simplexRatio,simplexGramTilt]
    rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg hms.le (mul_nonneg (pow_nonneg hG.le _) hM.le))]
    have he : Real.Gamma ((↑(n+1):ℝ)*s)/(Real.Gamma s^(n+1)*Real.Gamma (↑(n+1):ℝ))*
        Real.Gamma (↑(n+1):ℝ)=Real.Gamma ((↑(n+1):ℝ)*s)/Real.Gamma s^(n+1) := by
      field_simp [hG.ne',hM.ne']
    rw [he]
  · simp [dirichletPDF,hu]

private theorem spectralRatio_product (s : ℝ) (hs : 0<s) (n : ℕ) :
    simplexRatio s (n+1)*(((n+1).factorial:ℕ):ℝ)/circularBetaNormalizer s (n+1)=s^n := by
  have hG := Real.Gamma_pos_of_pos hs
  have hms : 0<((n+1:ℕ):ℝ)*s := by positivity
  have hGM := Real.Gamma_pos_of_pos hms
  unfold simplexRatio circularBetaNormalizer
  rw [add_comm 1 (((n+1:ℕ):ℝ)*s),Real.Gamma_add_one hms.ne',add_comm 1 s,Real.Gamma_add_one hs.ne',
    mul_pow,show Real.Gamma ((n+1:ℕ):ℝ)=(n.factorial:ℝ) by
      simpa using Real.Gamma_nat_eq_factorial n,Nat.factorial_succ,Nat.cast_mul,pow_succ s]
  field_simp [hs.ne',hG.ne',hGM.ne',Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  <;> ring

private def spectralGramTilt (s : ℝ) {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (p.2 i))).det *
    ∏ i,fullDirichletCoordinates p.1 i)^(s-1))

private theorem measurable_spectralGramTilt (s : ℝ) (n : ℕ) :
    Measurable (spectralGramTilt s (n:=n)) := by
  unfold spectralGramTilt
  have hnode : Measurable (fun p : (Fin n→ℝ)×FullTorus (n+1)=>
      Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (p.2 i))).det) :=
    (continuous_nodeGram (n+1)).measurable.comp measurable_snd
  have hw : Measurable (fun p : (Fin n→ℝ)×FullTorus (n+1)=>∏ i,fullDirichletCoordinates p.1 i) := by fun_prop
  exact ENNReal.measurable_ofReal.comp ((hnode.mul hw).pow_const (s-1))

private theorem circularSpectralLaw_tilt (s : ℝ) (hs : 0<s) (n : ℕ) :
    (dirichletLaw (fun _ : Fin (n+1)=>s)).prod (circularBetaNodeLaw s (n+1))=
      ENNReal.ofReal (s^n) •
        ((dirichletLaw (fun _ : Fin (n+1)=>1)).prod (cueLaw (n+1))).withDensity (spectralGramTilt s) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>1) (fun _=>zero_lt_one)
  haveI := cueLaw_probability (N:=n+1)
  let μ := (dirichletLaw (fun _ : Fin (n+1)=>1)).prod (cueLaw (n+1))
  rw [dirichletLaw_gram_tilt s hs n,circularBetaNodeLaw_tilt s hs (n+1),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    prod_withDensity (μ:=dirichletLaw (fun _ : Fin (n+1)=>1)) (ν:=cueLaw (n+1))
      (measurable_simplexGramTilt s n) (measurable_nodeGramTilt s (n+1))]
  have hratio : 0≤simplexRatio s (n+1) := by
    unfold simplexRatio
    exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hs).le _) (Real.Gamma_pos_of_pos (by positivity)).le)
  rw [← ENNReal.ofReal_mul hratio,← mul_div_assoc,spectralRatio_product s hs n]
  have he : (fun p : (Fin n→ℝ)×FullTorus (n+1)=>simplexGramTilt s p.1*nodeGramTilt s p.2)=ᵐ[μ] spectralGramTilt s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dirichletLaw_supported (fun _ : Fin (n+1)=>1))] with p hp
    unfold simplexGramTilt nodeGramTilt spectralGramTilt
    have hweights : 0≤∏ i,fullDirichletCoordinates p.1 i :=
      Finset.prod_nonneg (fun i _=>(fullWeights_positive p.1 hp i).le)
    rw [Real.mul_rpow (Complex.normSq_nonneg _) hweights,← ENNReal.ofReal_mul (Real.rpow_nonneg hweights _)]
    congr 1
    ring
  rw [withDensity_congr_ae he]

def circleSpectralRawParameters {n : ℕ} (p : (Fin n→ℝ)×FullTorus (n+1)) : Fin (n+1)→ℂ :=
  (circleSpectralParameters p).val

theorem measurable_circleSpectralRawParameters (n : ℕ) :
    Measurable (circleSpectralRawParameters (n:=n)) :=
  measurable_subtype_coe.comp (measurable_circleSpectralParameters n)

private theorem baseParameterLaw_spectral (n : ℕ) :
    circularCMVParameterLaw 1 n=
      Measure.map circleSpectralRawParameters
        ((dirichletLaw (fun _ : Fin (n+1)=>1)).prod (cueLaw (n+1))) := by
  have h := congrArg (Measure.map (Subtype.val : CMVParameterSpace n→(Fin (n+1)→ℂ)))
    (unitaryParameters_cue_law n)
  rw [Measure.map_map measurable_subtype_coe (measurable_unitaryParameters n),
    Measure.map_map measurable_subtype_coe (measurable_circleSpectralParameters n)] at h
  exact (haar_unitaryParameters_law n).symm.trans h

/-- The exact finite complex Killip–Nenciu circular beta matrix
parameter law for every s=β/2>0, with the genuine independent
Dirichlet endpoint masses and circular Haar Vandermonde law. -/
theorem killipNenciuCircular_parameter_law (s : ℝ) (hs : 0<s) (n : ℕ) :
    circularCMVParameterLaw s n=
      Measure.map circleSpectralRawParameters
        ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (circularBetaNodeLaw s (n+1))) := by
  haveI := cueLaw_probability (N:=n+1)
  let μ := (dirichletLaw (fun _ : Fin (n+1)=>1)).prod (cueLaw (n+1))
  rw [circularCMVParameterLaw_tilt s hs n,baseParameterLaw_spectral n,circularSpectralLaw_tilt s hs n,
    Measure.map_smul _ (measurable_circleSpectralRawParameters n).aemeasurable]
  have he : (parameterGramTilt s ∘ circleSpectralRawParameters)=ᵐ[μ] spectralGramTilt s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dirichletLaw_supported (fun _ : Fin (n+1)=>1)),
      Measure.quasiMeasurePreserving_snd.ae (cueLaw_ae_distinct_nodes n)] with p hw hz
    let d := circleDataOfSpectral p hw hz
    have hparam : circleSpectralRawParameters p=verblunsky d := circleSpectralParameters_actual p hw hz
    change parameterGramTilt s (circleSpectralRawParameters p)=spectralGramTilt s p
    rw [hparam]
    unfold parameterGramTilt parameterGram spectralGramTilt
    rw [verblunsky_gram_determinant d]
    rfl
  rw [← map_density_comp μ (measurable_circleSpectralRawParameters n) (measurable_parameterGramTilt s n),
    withDensity_congr_ae he]

/-- Actual native CMV matrix law: sampling the independent complex
Verblunsky parameters agrees exactly with the pushforward of the
genuine circular beta nodes and independent Dirichlet spectral
weights. -/
theorem killipNenciuCircular_matrix_law (s : ℝ) (hs : 0<s) (n : ℕ) :
    Measure.map cmvMatrix (circularCMVParameterLaw s n)=
      Measure.map (cmvMatrix ∘ circleSpectralRawParameters)
        ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (circularBetaNodeLaw s (n+1))) := by
  rw [killipNenciuCircular_parameter_law s hs n,Measure.map_map (continuous_cmvMatrix (n+1)).measurable
    (measurable_circleSpectralRawParameters n)]


theorem circularBetaNodeLaw_ae_distinct (s : ℝ) (hs : 0<s) (n : ℕ) :
    ∀ᵐ z ∂circularBetaNodeLaw s (n+1),Function.Injective (fun i=>un1Entry (z i)) := by
  rw [circularBetaNodeLaw_tilt s hs]
  exact Measure.smul_absolutelyContinuous.ae_le
    ((withDensity_absolutelyContinuous _ _).ae_le (cueLaw_ae_distinct_nodes n))

/-- In the actual spectral coupling, the circular beta nodes are the
true eigenvalues of the sampled CMV matrix and the Dirichlet weights
are the squared first coordinates of its actual unitary eigenbasis. -/
theorem killipNenciuCircular_spectral_actual (s : ℝ) (hs : 0<s) (n : ℕ) :
    ∀ᵐ p ∂(dirichletLaw (fun _ : Fin (n+1)=>s)).prod (circularBetaNodeLaw s (n+1)),
      ∃ W : UN (n+1),
        cmvMatrix (circleSpectralRawParameters p)=
          W.val*Matrix.diagonal (fun i=>un1Entry (p.2 i))*W.valᴴ ∧
        ∀ i,fullDirichletCoordinates p.1 i=Complex.normSq (W.val 0 i) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>s) (fun _=>hs)
  haveI := circularBetaNodeLaw_probability s hs (n+1)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dirichletLaw_supported (fun _ : Fin (n+1)=>s)),
    Measure.quasiMeasurePreserving_snd.ae (circularBetaNodeLaw_ae_distinct s hs n)] with p hw hz
  let d := circleDataOfSpectral p hw hz
  let B : UN (n+1) := ⟨chiMatrix d,Matrix.mem_unitaryGroup_iff'.mpr (chiMatrix_gram d)⟩
  have hp : circleSpectralRawParameters p=verblunsky d := circleSpectralParameters_actual p hw hz
  refine ⟨B⁻¹,?_,?_⟩
  · rw [hp]
    change cmvMatrix (verblunsky d)=(chiMatrix d)ᴴ*Matrix.diagonal d.z*((chiMatrix d)ᴴ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose]
    exact (cmv_diagonalization d).symm
  · intro i
    change d.w i=Complex.normSq ((chiMatrix d)ᴴ 0 i)
    rw [Matrix.conjTranspose_apply,chiMatrix_first_column,Complex.star_def,Complex.normSq_conj,
      Complex.normSq_ofReal,Real.mul_self_sqrt (d.weight_pos i).le]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
