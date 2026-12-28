/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularJacobiLogarithm
public import TruthMines.Core.Probability.FreeProbability.CircularJacobiCharge

/-! # The complete finite complex circular Jacobi CMV ensemble

For every beta>0 and complex charge delta with real part greater than
minus one half, the independent deformed coefficients have their actual
normalized charge-tilted disk and circle laws. The inverse deformation
gives native CMV matrices with the exact circular Jacobi eigenvalue
density and independent actual Dirichlet spectral masses. This is the
finite complex CMV model of Bourgade–Nikeghbali–Rouault (2009),
Theorems 3.2–3.3 and Section 4 (CMV remark after Theorem 4.1).
The asymmetric Morris normalization is Forrester, Log-Gases and
Random Matrices, Section 4.1, equation (4.4).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Complex Real Matrix Finset Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open TruthMines.Core.Probability.DirichletSimplex
attribute [local fun_prop] continuous_un1Entry

def jacobiDiskLaw (k : ℝ) (δ : ℂ) : Measure ℂ :=
  ENNReal.ofReal ((jacobiChargeNormalizer k δ)⁻¹) • (complexDiskLaw k).withDensity (jacobiChargeWeight δ)

def jacobiTerminalLaw (δ : ℂ) : Measure ℂ :=
  ENNReal.ofReal ((jacobiChargeNormalizer 0 δ)⁻¹) •
    (Measure.map un1Entry (unHaar 1)).withDensity (jacobiChargeWeight δ)

/-- The independent interior marginal in the original complex plane,
relative to its actual Lebesgue measure. -/
theorem jacobiDiskLaw_density (k : ℝ) (δ : ℂ) (hk : 0<k) :
    jacobiDiskLaw k δ=ENNReal.ofReal ((jacobiChargeNormalizer k δ)⁻¹) •
      volume.withDensity (diskLebesgueDensity k*jacobiChargeWeight δ) := by
  rw [jacobiDiskLaw,complexDiskLaw_density k hk,← withDensity_mul _
    (measurable_diskLebesgueDensity k) (measurable_jacobiChargeWeight δ)]

/-- The endpoint marginal is the normalized charge density of actual
circle Haar, pushed into the complex plane. -/
theorem jacobiTerminalLaw_density (δ : ℂ) :
    jacobiTerminalLaw δ=Measure.map un1Entry
      (ENNReal.ofReal ((jacobiChargeNormalizer 0 δ)⁻¹) •
        (unHaar 1).withDensity (jacobiChargeWeight δ∘un1Entry)) := by
  rw [jacobiTerminalLaw,Measure.map_smul _ continuous_un1Entry.measurable.aemeasurable,
    map_density_comp _ continuous_un1Entry.measurable (measurable_jacobiChargeWeight δ)]

private theorem normalized_density_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X→ℝ≥0∞) (Z : ℝ) (hZ : 0<Z)
    (hm : (∫⁻ x,w x ∂μ)=ENNReal.ofReal Z) :
    IsProbabilityMeasure (ENNReal.ofReal Z⁻¹ • μ.withDensity w) := by
  constructor
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hm,
    smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),inv_mul_cancel₀ hZ.ne',ENNReal.ofReal_one]

theorem jacobiDiskLaw_probability (k : ℝ) (δ : ℂ) (hk : 0<k) (hδ : -(1/2:ℝ)<δ.re) :
    IsProbabilityMeasure (jacobiDiskLaw k δ) :=
  normalized_density_mass _ _ _ (jacobiChargeNormalizer_pos k δ hk.le hδ)
    (jacobiDisk_charge_mass k δ hk hδ)

theorem jacobiTerminalLaw_probability (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) :
    IsProbabilityMeasure (jacobiTerminalLaw δ) := by
  refine normalized_density_mass _ _ _ (jacobiChargeNormalizer_pos 0 δ le_rfl hδ) ?_
  rw [lintegral_map (measurable_jacobiChargeWeight δ) continuous_un1Entry.measurable]
  exact jacobiCircle_charge_mass δ hδ

/-- The independent deformed coefficient law, with the explicit
individual normalized disk and terminal charge measures. -/
def jacobiDeformedLaw (s : ℝ) (δ : ℂ) : (n : ℕ)→Measure (Fin (n+1)→ℂ)
  | 0=>Measure.map (fun z : ℂ=>fun _ : Fin 1=>z) (jacobiTerminalLaw δ)
  | n+1=>Measure.map (fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ))
      ((jacobiDiskLaw (s*(n+1)) δ).prod (jacobiDeformedLaw s δ n))

theorem jacobiDeformedLaw_probability (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re)
    (n : ℕ) : IsProbabilityMeasure (jacobiDeformedLaw s δ n) := by
  induction n with
  | zero =>
    haveI := jacobiTerminalLaw_probability δ hδ
    unfold jacobiDeformedLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun z : ℂ=>fun _ : Fin 1=>z) _)).2 inferInstance
  | succ n ih =>
    haveI := ih
    haveI := jacobiDiskLaw_probability (s*(n+1)) δ (by positivity) hδ
    rw [jacobiDeformedLaw]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_consCoefficients n).aemeasurable).2 inferInstance

def jacobiDeformedMarginal (s : ℝ) (δ : ℂ) (n : ℕ) (i : Fin (n+1)) : Measure ℂ :=
  if i.val<n then jacobiDiskLaw (s*(n-i.val:ℕ)) δ else jacobiTerminalLaw δ

private theorem jacobiDeformedMarginal_probability (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re)
    (n : ℕ) (i : Fin (n+1)) : IsProbabilityMeasure (jacobiDeformedMarginal s δ n i) := by
  unfold jacobiDeformedMarginal
  split_ifs with h
  · exact jacobiDiskLaw_probability _ δ (mul_pos hs (by exact_mod_cast Nat.sub_pos_of_lt h)) hδ
  · exact jacobiTerminalLaw_probability δ hδ

theorem jacobiDeformedLaw_eq_pi (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    jacobiDeformedLaw s δ n=Measure.pi (jacobiDeformedMarginal s δ n) := by
  haveI (m : ℕ) (i : Fin (m+1)) := jacobiDeformedMarginal_probability s hs δ hδ m i
  induction n with
  | zero =>
    symm
    apply Measure.pi_eq
    intro A hA
    have hm : Measurable (fun z : ℂ=>fun _ : Fin 1=>z) := by fun_prop
    rw [jacobiDeformedLaw,Measure.map_apply hm (MeasurableSet.univ_pi hA),Fin.prod_univ_one]
    have he : (fun z : ℂ=>fun _ : Fin 1=>z) ⁻¹' (univ.pi A)=A 0 := by
      ext z
      simp [Set.mem_univ_pi,Fin.forall_fin_one]
    rw [he,jacobiDeformedMarginal]
    simp
  | succ n ih =>
    haveI := jacobiDeformedLaw_probability s hs δ hδ n
    symm
    apply Measure.pi_eq
    intro A hA
    rw [jacobiDeformedLaw,Measure.map_apply (measurable_consCoefficients n) (MeasurableSet.univ_pi hA),
      Fin.prod_univ_succ]
    have he : (fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ)) ⁻¹' (univ.pi A)=
        (A 0) ×ˢ (univ.pi (fun i=>A i.succ)) := by
      ext p
      simp [Set.mem_univ_pi,Fin.forall_fin_succ]
    rw [he,Measure.prod_prod,ih,Measure.pi_pi]
    have hzero : jacobiDeformedMarginal s δ (n+1) 0=jacobiDiskLaw (s*(n+1)) δ := by
      simp [jacobiDeformedMarginal]
    have htail (i : Fin (n+1)) : jacobiDeformedMarginal s δ (n+1) i.succ=jacobiDeformedMarginal s δ n i := by
      simp [jacobiDeformedMarginal,Fin.val_succ]
    rw [hzero]
    simp_rw [htail]

def jacobiParamNormalizer (s : ℝ) (δ : ℂ) : ℕ→ℝ
  | 0=>jacobiChargeNormalizer 0 δ
  | n+1=>jacobiChargeNormalizer (s*(n+1)) δ*jacobiParamNormalizer s δ n

theorem jacobiParamNormalizer_pos (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    0<jacobiParamNormalizer s δ n := by
  induction n with
  | zero => exact jacobiChargeNormalizer_pos 0 δ le_rfl hδ
  | succ n ih =>
    exact mul_pos (jacobiChargeNormalizer_pos _ δ (by positivity) hδ) ih

theorem jacobiParamNormalizer_eq_prod (s : ℝ) (δ : ℂ) (n : ℕ) :
    jacobiParamNormalizer s δ n=∏ i : Fin (n+1),jacobiChargeNormalizer (s*(n-i.val:ℕ)) δ := by
  induction n with
  | zero => simp [jacobiParamNormalizer,Fin.prod_univ_one]
  | succ n ih =>
    rw [jacobiParamNormalizer,Fin.prod_univ_succ,ih]
    simp [Fin.val_succ]

def jacobiChargeProduct (δ : ℂ) {n : ℕ} (a : Fin (n+1)→ℂ) : ℝ≥0∞ :=
  ∏ i,jacobiChargeWeight δ (a i)

@[fun_prop] theorem measurable_jacobiChargeProduct (δ : ℂ) (n : ℕ) :
    Measurable (jacobiChargeProduct δ (n:=n)) := by unfold jacobiChargeProduct;fun_prop

theorem jacobiDeformedLaw_tilt (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    jacobiDeformedLaw s δ n=ENNReal.ofReal ((jacobiParamNormalizer s δ n)⁻¹) •
      (circularCMVParameterLaw s n).withDensity (jacobiChargeProduct δ) := by
  induction n with
  | zero =>
    let F : ℂ→Fin 1→ℂ := fun z _=>z
    have hF : Measurable F := by unfold F;fun_prop
    have he : jacobiChargeWeight δ=jacobiChargeProduct δ ∘ F := by
      funext z
      simp [jacobiChargeProduct,F,Fin.prod_univ_one]
    rw [jacobiDeformedLaw,jacobiTerminalLaw,jacobiParamNormalizer,Measure.map_smul _ hF.aemeasurable,
      he,map_density_comp _ hF (measurable_jacobiChargeProduct δ 0)]
    congr 2
    unfold circularCMVParameterLaw
    rw [Measure.map_map hF continuous_un1Entry.measurable]
    rfl
  | succ n ih =>
    haveI := complexDiskLaw_probability (s*(n+1)) (by positivity)
    haveI := circularCMVParameterLaw_probability s hs n
    let μ := (complexDiskLaw (s*(n+1))).prod (circularCMVParameterLaw s n)
    let F : ℂ×(Fin (n+1)→ℂ)→Fin (n+2)→ℂ := fun p=>Fin.cons p.1 p.2
    have hF : Measurable F := measurable_consCoefficients n
    rw [jacobiDeformedLaw,jacobiDiskLaw,ih,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      prod_withDensity (μ:=complexDiskLaw (s*(n+1))) (ν:=circularCMVParameterLaw s n)
        (measurable_jacobiChargeWeight δ) (measurable_jacobiChargeProduct δ n),
      circularCMVParameterLaw,jacobiParamNormalizer]
    have he : (fun p : ℂ×(Fin (n+1)→ℂ)=>jacobiChargeWeight δ p.1*jacobiChargeProduct δ p.2)=
      jacobiChargeProduct δ∘F := by
      funext p
      simp [jacobiChargeProduct,F,Fin.prod_univ_succ]
    change Measure.map F ((ENNReal.ofReal ((jacobiChargeNormalizer (s*(n+1)) δ)⁻¹)*
        ENNReal.ofReal ((jacobiParamNormalizer s δ n)⁻¹)) •
      μ.withDensity (fun p=>jacobiChargeWeight δ p.1*jacobiChargeProduct δ p.2))=_
    rw [Measure.map_smul _ hF.aemeasurable,he,map_density_comp μ hF (measurable_jacobiChargeProduct δ (n+1)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (jacobiChargeNormalizer_pos _ δ (by positivity) hδ).le),mul_inv]

/-- The tilted sample remains in the genuine finite admissible
coefficient space almost surely; inverse deformation is therefore
also admissible. -/
theorem jacobiDeformedLaw_ae_admissible (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re)
    (n : ℕ) : ∀ᵐ g ∂jacobiDeformedLaw s δ n,AdmissibleCMV (ordinaryVerblunskyParameters g) := by
  rw [jacobiDeformedLaw_tilt s hs δ hδ n]
  have hAC : ENNReal.ofReal ((jacobiParamNormalizer s δ n)⁻¹) •
      (circularCMVParameterLaw s n).withDensity (jacobiChargeProduct δ)≪circularCMVParameterLaw s n :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  filter_upwards [hAC.ae_le (circularCMVParameterLaw_ae_admissible s hs n)] with g hg
  exact jacobiUndeformAux_admissible n 1 (by simp) g hg

def jacobiNodeWeight (δ : ℂ) {m : ℕ} (z : FullTorus m) : ℝ≥0∞ :=
  ∏ i,jacobiChargeWeight δ (un1Entry (z i))

@[fun_prop] theorem measurable_jacobiNodeWeight (δ : ℂ) (m : ℕ) :
    Measurable (jacobiNodeWeight δ (m:=m)) := by unfold jacobiNodeWeight;fun_prop

/-- The exact normalized circular Jacobi node probability law,
relative to the full labeled unit-circle Haar product. -/
def jacobiNodeLaw (s : ℝ) (δ : ℂ) (n : ℕ) : Measure (FullTorus (n+1)) :=
  ENNReal.ofReal ((jacobiParamNormalizer s δ n)⁻¹) •
    (circularBetaNodeLaw s (n+1)).withDensity (jacobiNodeWeight δ)

private theorem chargeProduct_spectral {n : ℕ} (δ : ℂ) (p : (Fin n→ℝ)×FullTorus (n+1))
    (hw : p.1∈openDirichletSimplex n)
    (hz : Function.Injective (fun i=>un1Entry (p.2 i)))
    (h1 : ∀ i,un1Entry (p.2 i)≠1) :
    jacobiChargeProduct δ (deformedVerblunskyParameters (circleSpectralRawParameters p))=
      jacobiNodeWeight δ p.2 := by
  let d := circleDataOfSpectral p hw hz
  have hp : circleSpectralRawParameters p=verblunsky d := circleSpectralParameters_actual p hw hz
  rw [hp,jacobiChargeProduct,jacobiNodeWeight]
  simp only [jacobiChargeWeight,← ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _),← Real.exp_sum]
  congr 2
  have hlog := deformedVerblunsky_log_sum d h1
  have hlinear (f : Fin (n+1)→ℂ) : ∑ i,2*(δ*f i).re=2*(δ*(∑ i,f i)).re := by
    rw [Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  rw [hlinear,hlinear,hlog]
  rfl

private theorem ae_jacobi_nodes_regular (m : ℕ) :
    ∀ᵐ z : FullTorus m ∂fullHaar m,∀ i,un1Entry (z i)≠1 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (μ:=fun _ : Fin m=>unHaar 1) i).quasiMeasurePreserving.ae
    ae_jacobi_charge_regular

private theorem circularBeta_nodes_regular (s : ℝ) (m : ℕ) :
    ∀ᵐ z : FullTorus m ∂circularBetaNodeLaw s m,∀ i,un1Entry (z i)≠1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_jacobi_nodes_regular m)

/-- The full complex-charge deformed Verblunsky spectral law,
with unchanged independent symmetric Dirichlet spectral masses. -/
theorem circularJacobi_deformed_law (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    jacobiDeformedLaw s δ n=
      Measure.map (deformedVerblunskyParameters ∘ circleSpectralRawParameters)
        ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (jacobiNodeLaw s δ n)) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>s) (fun _=>hs)
  haveI := circularBetaNodeLaw_probability s hs (n+1)
  let μ := (dirichletLaw (fun _ : Fin (n+1)=>s)).prod (circularBetaNodeLaw s (n+1))
  let F : (Fin n→ℝ)×FullTorus (n+1)→Fin (n+1)→ℂ :=
    deformedVerblunskyParameters∘circleSpectralRawParameters
  have hF : Measurable F := (measurable_deformedVerblunskyParameters n).comp (measurable_circleSpectralRawParameters n)
  have hbase : circularCMVParameterLaw s n=Measure.map F μ := by
    have h := (deformedVerblunsky_preserving s hs n).map_eq
    rw [killipNenciuCircular_parameter_law s hs n,
      Measure.map_map (measurable_deformedVerblunskyParameters n) (measurable_circleSpectralRawParameters n)] at h
    exact (killipNenciuCircular_parameter_law s hs n).trans h.symm
  have he : jacobiChargeProduct δ ∘ F=ᵐ[μ] fun p=>jacobiNodeWeight δ p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dirichletLaw_supported (fun _ : Fin (n+1)=>s)),
      Measure.quasiMeasurePreserving_snd.ae (circularBetaNodeLaw_ae_distinct s hs n),
      Measure.quasiMeasurePreserving_snd.ae (circularBeta_nodes_regular s (n+1))] with p hw hz h1
    exact chargeProduct_spectral δ p hw hz h1
  rw [jacobiDeformedLaw_tilt s hs δ hδ n,hbase,← map_density_comp μ hF (measurable_jacobiChargeProduct δ n),
    withDensity_congr_ae he,jacobiNodeLaw,Measure.prod_smul_right,
    prod_withDensity_right (measurable_jacobiNodeWeight δ (n+1)),Measure.map_smul _ hF.aemeasurable]

theorem jacobiNodeLaw_probability (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    IsProbabilityMeasure (jacobiNodeLaw s δ n) := by
  haveI := jacobiDeformedLaw_probability s hs δ hδ n
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>s) (fun _=>hs)
  have hm : Measurable (deformedVerblunskyParameters ∘ circleSpectralRawParameters (n:=n)) :=
    (measurable_deformedVerblunskyParameters n).comp (measurable_circleSpectralRawParameters n)
  haveI : IsProbabilityMeasure (Measure.map (deformedVerblunskyParameters ∘ circleSpectralRawParameters (n:=n))
      ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (jacobiNodeLaw s δ n))) := by
    rw [← circularJacobi_deformed_law s hs δ hδ n]
    infer_instance
  have hp := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).1
    (show IsProbabilityMeasure (Measure.map (deformedVerblunskyParameters ∘ circleSpectralRawParameters (n:=n))
      ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (jacobiNodeLaw s δ n))) from inferInstance)
  haveI := circularBetaNodeLaw_probability s hs (n+1)
  haveI : SFinite (jacobiNodeLaw s δ n) := by unfold jacobiNodeLaw;infer_instance
  constructor
  have h := hp.measure_univ
  rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at h
  exact h

/-- The asymmetric Morris normalizer with two conjugate complex charges. -/
def asymmetricMorrisNormalizer (s : ℝ) (δ : ℂ) (n : ℕ) : ℝ :=
  circularBetaNormalizer s (n+1)*jacobiParamNormalizer s δ n

theorem asymmetricMorrisNormalizer_pos (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    0<asymmetricMorrisNormalizer s δ n :=
  mul_pos (circularBetaNormalizer_pos s hs _) (jacobiParamNormalizer_pos s hs δ hδ n)

/-- The actual asymmetric Morris integrand: positive real log weight
times the Vandermonde modulus to power beta=2s. -/
def asymmetricMorrisWeight (s : ℝ) (δ : ℂ) {m : ℕ} (z : FullTorus m) : ℝ≥0∞ :=
  ENNReal.ofReal ((Complex.normSq (Matrix.vandermonde (fun i=>un1Entry (z i))).det)^s)*
    jacobiNodeWeight δ z

theorem measurable_asymmetricMorrisWeight (s : ℝ) (δ : ℂ) (m : ℕ) :
    Measurable (asymmetricMorrisWeight s δ (m:=m)) := by
  unfold asymmetricMorrisWeight
  exact (ENNReal.measurable_ofReal.comp ((continuous_nodeGram m).measurable.pow_const s)).mul
    (measurable_jacobiNodeWeight δ m)

theorem jacobiNodeLaw_density (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    jacobiNodeLaw s δ n=ENNReal.ofReal ((asymmetricMorrisNormalizer s δ n)⁻¹) •
      (fullHaar (n+1)).withDensity (asymmetricMorrisWeight s δ) := by
  have h := circularBetaNormalizer_pos s hs (n+1)
  have hz := jacobiParamNormalizer_pos s hs δ hδ n
  rw [jacobiNodeLaw,circularBetaNodeLaw,← withDensity_mul _ (measurable_circularNodeDensity s (n+1))
    (measurable_jacobiNodeWeight δ (n+1))]
  have he : circularNodeDensity s (n+1)*jacobiNodeWeight δ=
      ENNReal.ofReal ((circularBetaNormalizer s (n+1))⁻¹) • asymmetricMorrisWeight s δ := by
    funext z
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,circularNodeDensity,asymmetricMorrisWeight]
    rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr h.le),mul_assoc]
  rw [he,withDensity_smul _ (measurable_asymmetricMorrisWeight s δ (n+1)),smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le),← mul_inv, mul_comm (jacobiParamNormalizer s δ n),
    asymmetricMorrisNormalizer]

/-- The exact all-rank complex-charge circular integral, with no
assumed normalization constant or restriction to integer charges. -/
theorem asymmetricMorris_lintegral (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    ∫⁻ z,asymmetricMorrisWeight s δ z ∂fullHaar (n+1)=
      ENNReal.ofReal (asymmetricMorrisNormalizer s δ n) := by
  have h := asymmetricMorrisNormalizer_pos s hs δ hδ n
  have H := (jacobiNodeLaw_probability s hs δ hδ n).measure_univ
  rw [jacobiNodeLaw_density s hs δ hδ n,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,smul_eq_mul] at H
  have he : ENNReal.ofReal (asymmetricMorrisNormalizer s δ n)*
      ENNReal.ofReal ((asymmetricMorrisNormalizer s δ n)⁻¹)=1 := by
    rw [← ENNReal.ofReal_mul h.le,mul_inv_cancel₀ h.ne',ENNReal.ofReal_one]
  calc ∫⁻ z,asymmetricMorrisWeight s δ z ∂fullHaar (n+1)=
      ENNReal.ofReal (asymmetricMorrisNormalizer s δ n)*
       (ENNReal.ofReal ((asymmetricMorrisNormalizer s δ n)⁻¹)*
          ∫⁻ z,asymmetricMorrisWeight s δ z ∂fullHaar (n+1)) := by rw [← mul_assoc,he,one_mul]
    _ = ENNReal.ofReal (asymmetricMorrisNormalizer s δ n) := by rw [H,mul_one]

theorem asymmetricMorrisNormalizer_gamma_product (s : ℝ) (δ : ℂ) (n : ℕ) :
    asymmetricMorrisNormalizer s δ n=
      Real.Gamma (1+((n+1:ℕ):ℝ)*s)/Real.Gamma (1+s)^(n+1)*
        ∏ i : Fin (n+1), (Real.Gamma (s*(n-i.val:ℕ)+1)*
          Real.Gamma (s*(n-i.val:ℕ)+1+2*δ.re)/
          ‖Complex.Gamma ((s*(n-i.val:ℕ)+1:ℝ)+δ)‖^2) := by
  rw [asymmetricMorrisNormalizer,circularBetaNormalizer,jacobiParamNormalizer_eq_prod] <;> rfl

/-- The classical asymmetric Morris product, written directly in
the ascending circle dimension rather than as a Dyson mass and the
separate radial normalizers. -/
theorem asymmetricMorrisNormalizer_classical_product (s : ℝ) (hs : 0<s) (δ : ℂ)
    (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    asymmetricMorrisNormalizer s δ n=
      ∏ i : Fin (n+1),
        Real.Gamma (s*((i.val+1:ℕ):ℝ)+1)*Real.Gamma (s*(i.val:ℝ)+1+2*δ.re)/
          (Real.Gamma (1+s)*‖Complex.Gamma ((s*(i.val:ℝ)+1:ℝ)+δ)‖^2) := by
  have hG := (Real.Gamma_pos_of_pos (show 0<1+s by positivity)).ne'
  have hd (m : ℕ) : circularBetaNormalizer s m=
      Real.Gamma (s*(m:ℝ)+1)/Real.Gamma (1+s)^m := by
    unfold circularBetaNormalizer
    rw [show 1+(m:ℝ)*s=s*(m:ℝ)+1 by ring]
  induction n with
  | zero =>
    have h1 : circularBetaNormalizer s 1=1 := by simp [circularBetaNormalizer,hG]
    rw [asymmetricMorrisNormalizer,h1,one_mul,jacobiParamNormalizer,Fin.prod_univ_one]
    unfold jacobiChargeNormalizer
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_add,Nat.zero_add,Nat.cast_one,one_mul,mul_one,
      Real.Gamma_one]
    rw [add_comm s 1]
    have hC : ‖Complex.Gamma ((1:ℂ)+δ)‖≠0 :=
      norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
    field_simp [hG,hC]
    simp [mul_comm]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih]
    unfold asymmetricMorrisNormalizer
    rw [jacobiParamNormalizer,hd,hd,jacobiChargeNormalizer]
    have hA := (Real.Gamma_pos_of_pos (show 0<s*((n+1:ℕ):ℝ)+1 by positivity)).ne'
    have hn : 0≤s*((n+1:ℕ):ℝ) := by positivity
    have hC : ‖Complex.Gamma ((s*((n+1:ℕ):ℝ)+1:ℝ)+δ)‖≠0 :=
      norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.add_re,Complex.ofReal_re]
        linarith only [hn,hδ]))
    rw [pow_succ]
    simp only [Nat.cast_add,Nat.cast_one] at hA hC ⊢
    field_simp [hG,hA,hC] <;> ring

/-- Native CMV matrix obtained by inverting the deformed coordinates. -/
def jacobiNativeCMV {n : ℕ} (g : Fin (n+1)→ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  cmvMatrix (ordinaryVerblunskyParameters g)

theorem circularJacobi_nativeCMV_law (s : ℝ) (hs : 0<s) (δ : ℂ) (hδ : -(1/2:ℝ)<δ.re) (n : ℕ) :
    Measure.map jacobiNativeCMV (jacobiDeformedLaw s δ n)=
      Measure.map (cmvMatrix ∘ circleSpectralRawParameters)
        ((dirichletLaw (fun _ : Fin (n+1)=>s)).prod (jacobiNodeLaw s δ n)) := by
  have hM : Measurable (jacobiNativeCMV (n:=n)) :=
    (continuous_cmvMatrix (n+1)).measurable.comp (measurable_ordinaryVerblunskyParameters n)
  have hF : Measurable (deformedVerblunskyParameters ∘ circleSpectralRawParameters (n:=n)) :=
    (measurable_deformedVerblunskyParameters n).comp (measurable_circleSpectralRawParameters n)
  rw [circularJacobi_deformed_law s hs δ hδ n,Measure.map_map hM hF]
  congr 1
  funext p
  change cmvMatrix (jacobiUndeformAux n 1 (jacobiDeformAux n 1 (circleSpectralRawParameters p)))=
    cmvMatrix (circleSpectralRawParameters p)
  rw [jacobi_deform_inverse n 1 (by simp) (circleSpectralRawParameters p)
    (circleSpectralParameters p).prop]

/-- The coupled circular Jacobi nodes really are the eigenvalues of
the sampled native CMV matrix and the independent simplex entries
are squared endpoint coordinates of a genuine eigenbasis. -/
theorem circularJacobi_spectral_actual (s : ℝ) (hs : 0<s) (δ : ℂ) (n : ℕ) :
    ∀ᵐ p ∂(dirichletLaw (fun _ : Fin (n+1)=>s)).prod (jacobiNodeLaw s δ n),
      ∃ W : UN (n+1),
        jacobiNativeCMV (deformedVerblunskyParameters (circleSpectralRawParameters p))=
          W.val*Matrix.diagonal (fun i=>un1Entry (p.2 i))*W.valᴴ ∧
        ∀ i,fullDirichletCoordinates p.1 i=Complex.normSq (W.val 0 i) := by
  haveI := circularBetaNodeLaw_probability s hs (n+1)
  have hAC : jacobiNodeLaw s δ n≪circularBetaNodeLaw s (n+1) :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hACprod := (Measure.AbsolutelyContinuous.rfl (μ:=dirichletLaw (fun _ : Fin (n+1)=>s))).prod hAC
  filter_upwards [hACprod.ae_le (killipNenciuCircular_spectral_actual s hs n)] with p hp
  obtain ⟨W,hW,hw⟩ := hp
  refine ⟨W,?_,hw⟩
  change cmvMatrix (jacobiUndeformAux n 1 (jacobiDeformAux n 1 (circleSpectralRawParameters p)))=_
  rwa [jacobi_deform_inverse n 1 (by simp) (circleSpectralRawParameters p)
    (circleSpectralParameters p).prop]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
