/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVWeights
public import Mathlib.Probability.Distributions.Beta

/-! # Exact complex disk marginal and rotational phase law -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.DirichletSimplex
attribute [local fun_prop] continuous_un1Entry

private theorem dirichlet_two_beta (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map (fun u : Fin 1→ℝ=>u 0) (dirichletLaw ![a,b])=betaMeasure a b := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun u : Fin 1→ℝ=>f (u 0)) := hf.comp (measurable_pi_apply 0)
  have hB : Measurable (betaPDF a b) := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  rw [lintegral_map hf (measurable_pi_apply 0),dirichletLaw,betaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dirichletPDF _) hF,
    lintegral_withDensity_eq_lintegral_mul _ hB hf]
  have hp (u : Fin 1→ℝ) : dirichletPDF ![a,b] u=betaPDF a b (u 0) := by
    by_cases hx : 0<u 0 ∧ u 0<1
    · have hu : u∈openDirichletSimplex 1 := by simpa [openDirichletSimplex,Fin.forall_fin_one,Fin.sum_univ_one] using hx
      rw [dirichletPDF,Set.indicator_of_mem hu,betaPDF_of_pos_lt_one hx.1 hx.2]
      have hS : ∑ i : Fin 2, (![a,b] : Fin 2→ℝ) i=a+b := by simp [Fin.sum_univ_two]
      have hP : ∏ i : Fin 2,Real.Gamma ((![a,b]:Fin 2→ℝ) i)=Real.Gamma a*Real.Gamma b := by
        simp [Fin.prod_univ_two]
      have hlast : (Fin.last 1 : Fin 2)=1 := rfl
      have hw : dirichletWeight ![a,b] u=(u 0)^(a-1)*(1-u 0)^(b-1) := by
        simp [dirichletWeight,Fin.prod_univ_one,Fin.sum_univ_one,hlast]
      rw [hS,hP,hw]
      have haG := Real.Gamma_pos_of_pos ha
      have hbG := Real.Gamma_pos_of_pos hb
      have habG := Real.Gamma_pos_of_pos (add_pos ha hb)
      rw [← ENNReal.ofReal_mul (div_nonneg habG.le (mul_nonneg haG.le hbG.le)),ProbabilityTheory.beta]
      congr 1
      field_simp [haG.ne',hbG.ne',habG.ne'] <;> ring
    · have hu : u∉openDirichletSimplex 1 := by simpa [openDirichletSimplex,Fin.forall_fin_one,Fin.sum_univ_one] using hx
      rw [dirichletPDF,Set.indicator_of_notMem hu,betaPDF_eq,if_neg hx,ENNReal.ofReal_zero]
  simp only [Pi.mul_apply,hp]
  change ∫⁻ u : Fin 1→ℝ,(betaPDF a b ((MeasurableEquiv.funUnique (Fin 1) ℝ) u))*f ((MeasurableEquiv.funUnique (Fin 1) ℝ) u)=_
  exact (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp (hB.mul hf)

private theorem gamma_ratio_beta (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Measure.map (fun p : ℝ×ℝ=>p.1/(p.1+p.2)) ((gammaMeasure a 1).prod (gammaMeasure b 1))=
      betaMeasure a b := by
  let s : Fin 2→ℝ := ![a,b]
  have hs (i : Fin 2) : 0<s i := by fin_cases i <;> simp [s,ha,hb]
  haveI (i : Fin 2) := isProbabilityMeasure_gammaMeasure (hs i) zero_lt_one
  have hsplit := (measurePreserving_piFinTwo (fun i : Fin 2=>gammaMeasure (s i) 1)).map_eq
  change Measure.map (fun x : Fin 2→ℝ=>(x 0,x 1)) (Measure.pi (fun i=>gammaMeasure (s i) 1))=
    (gammaMeasure a 1).prod (gammaMeasure b 1) at hsplit
  rw [← hsplit,Measure.map_map (by fun_prop) (by fun_prop),← dirichlet_two_beta a b ha hb,
    ← gamma_normalizedPrefix_law s hs,Measure.map_map (measurable_pi_apply 0) (measurable_normalizedPrefix 1)]
  congr 1
  funext x
  simp [Function.comp_def,normalizedPrefix,Fin.sum_univ_two]

theorem dirichletLaw_first_marginal (n : ℕ) :
    Measure.map (fun u : Fin (n+1)→ℝ=>u 0) (dirichletLaw (fun _ : Fin (n+2)=>1))=
      betaMeasure 1 (n+1) := by
  let G := gammaMeasure 1 1
  haveI : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let Q := Measure.pi (fun _ : Fin (n+1)=>G)
  let P := Measure.pi (fun _ : Fin (n+2)=>G)
  have hdir := gamma_normalizedPrefix_law (fun _ : Fin (n+2)=>1) (fun _=>zero_lt_one)
  change Measure.map normalizedPrefix P=dirichletLaw (fun _ : Fin (n+2)=>1) at hdir
  rw [← hdir,Measure.map_map (measurable_pi_apply 0) (measurable_normalizedPrefix (n+1))]
  have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2)=>G) (0:Fin (n+2))).map_eq
  change Measure.map (fun x : Fin (n+2)→ℝ=>(x 0,fun i : Fin (n+1)=>x i.succ)) P=G.prod Q at hsplit
  have he : (fun u : Fin (n+1)→ℝ=>u 0) ∘ normalizedPrefix=
      (fun p : ℝ×(Fin (n+1)→ℝ)=>p.1/(p.1+∑ i,p.2 i)) ∘
        (fun x : Fin (n+2)→ℝ=>(x 0,fun i : Fin (n+1)=>x i.succ)) := by
    funext x
    simp [Function.comp_def,normalizedPrefix,Fin.sum_univ_succ]
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),hsplit]
  have hsum := gamma_sum_law (fun _ : Fin (n+1)=>1) (fun _=>zero_lt_one)
  change Measure.map (fun x : Fin (n+1)→ℝ=>∑ i,x i) Q=gammaMeasure (∑ _ : Fin (n+1), (1:ℝ)) 1 at hsum
  simp at hsum
  have he' : (fun p : ℝ×(Fin (n+1)→ℝ)=>p.1/(p.1+∑ i,p.2 i))=
      (fun p : ℝ×ℝ=>p.1/(p.1+p.2)) ∘ Prod.map id (fun x : Fin (n+1)→ℝ=>∑ i,x i) := rfl
  rw [he',← Measure.map_map (by fun_prop) (by fun_prop),← Measure.map_prod_map G Q measurable_id (by fun_prop),
    Measure.map_id,hsum]
  exact gamma_ratio_beta 1 (n+1) zero_lt_one (by positivity)

/-- The radius squared of the actual first Haar entry is Beta(1,n+1).
Conjugation of that entry preserves its squared modulus. -/
theorem leadingParameter_normSq_law (n : ℕ) :
    Measure.map (fun U : UN (n+2)=>Complex.normSq (leadingParameter U)) (unHaar (n+2))=
      betaMeasure 1 (n+1) := by
  have he : (fun U : UN (n+2)=>Complex.normSq (leadingParameter U))=
      (fun v : Fin (n+1)→ℝ=>v 0) ∘ haarWeightPrefix := by
    funext U
    rw [leadingParameter,Complex.star_def,Complex.normSq_conj]
    rfl
  rw [he,← Measure.map_map (measurable_pi_apply 0) (measurable_haarWeightPrefix (n+1)),
    haarWeightPrefix_law,dirichletLaw_first_marginal]

/-- The standard complex disk law with independent Haar phase and
squared radius Beta(1,a); equivalently the disk density
(a/π)(1-|z|²)^(a-1). -/
def complexDiskLaw (a : ℝ) : Measure ℂ :=
  Measure.map (fun p : ℝ×UN 1=>(Real.sqrt p.1:ℂ)*un1Entry p.2) ((betaMeasure 1 a).prod (unHaar 1))

theorem complexDiskLaw_probability (a : ℝ) (ha : 0<a) : IsProbabilityMeasure (complexDiskLaw a) := by
  haveI := isProbabilityMeasureBeta zero_lt_one ha
  unfold complexDiskLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun p : ℝ×UN 1=>(Real.sqrt p.1:ℂ)*un1Entry p.2) _)).2 inferInstance

private def headPhaseU (n : ℕ) (z : UN 1) : UN (n+2) :=
  ⟨Matrix.diagonal (fun i=>if i=0 then star (un1Entry z) else 1),
    SUNSchurWeingarten.diagonal_unitary _ (fun i=>by split_ifs <;> simp [un1Entry_norm])⟩

private theorem leadingParameter_headPhase (n : ℕ) (z : UN 1) (U : UN (n+2)) :
    leadingParameter (headPhaseU n z*U)=un1Entry z*leadingParameter U := by
  change star ((headPhaseU n z).val*U.val) 0 0=_
  simp [leadingParameter,headPhaseU,Matrix.diagonal_mul,star_mul,mul_comm]

private theorem circle_phase_average (f : ℂ→ℝ≥0∞) (a : ℂ) :
    (∫⁻ z, f (un1Entry z*a) ∂unHaar 1)=
      ∫⁻ z,f ((Real.sqrt (Complex.normSq a):ℂ)*un1Entry z) ∂unHaar 1 := by
  by_cases ha : a=0
  · simp [ha]
  let r := Real.sqrt (Complex.normSq a)
  have hr : 0<r := Real.sqrt_pos.2 (Complex.normSq_pos.2 ha)
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hnorm : ‖a/(r:ℂ)‖=1 := by
    rw [norm_div,Complex.norm_def,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact div_self hr.ne'
  let q := un1Scalar hnorm
  have he (z : UN 1) : un1Entry z*a=(r:ℂ)*un1Entry (q*z) := by
    rw [un1Entry_mul,un1Entry_scalar]
    field_simp [hrc]
  simp_rw [he]
  exact lintegral_mul_left_eq_self (fun z : UN 1=>f ((r:ℂ)*un1Entry z)) q

/-- The exact complex disk marginal of Haar U(n+2), not merely its
radial moments. -/
theorem leadingParameter_diskLaw (n : ℕ) :
    Measure.map (leadingParameter (n:=n)) (unHaar (n+2))=complexDiskLaw (n+1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  unfold complexDiskLaw
  rw [lintegral_map hf (continuous_leadingParameter n).measurable,
    lintegral_map hf (by fun_prop)]
  have hmeas : Measurable (fun p : UN 1×UN (n+2)=>f (un1Entry p.1*leadingParameter p.2)) := by
    exact hf.comp ((continuous_un1Entry.comp continuous_fst).mul ((continuous_leadingParameter n).comp continuous_snd)).measurable
  have hphase (z : UN 1) : (∫⁻ U,f (un1Entry z*leadingParameter U) ∂unHaar (n+2))=
      ∫⁻ U,f (leadingParameter U) ∂unHaar (n+2) := by
    simp_rw [← leadingParameter_headPhase n z]
    exact lintegral_mul_left_eq_self (fun U : UN (n+2)=>f (leadingParameter U)) (headPhaseU n z)
  have hleft : (∫⁻ U,f (leadingParameter U) ∂unHaar (n+2))=
      ∫⁻ U,∫⁻ z,f ((Real.sqrt (Complex.normSq (leadingParameter U)):ℂ)*un1Entry z)
        ∂unHaar 1 ∂unHaar (n+2) := by
    calc
      _=∫⁻ z,∫⁻ U,f (un1Entry z*leadingParameter U) ∂unHaar (n+2) ∂unHaar 1 := by
        simp_rw [hphase]
        simp
      _=∫⁻ U,∫⁻ z,f (un1Entry z*leadingParameter U) ∂unHaar 1 ∂unHaar (n+2) :=
        lintegral_lintegral_swap hmeas.aemeasurable
      _=_ := by simp_rw [circle_phase_average f]
  have hmd : Measurable (fun p : ℝ×UN 1=>f ((Real.sqrt p.1:ℂ)*un1Entry p.2)) := hf.comp (by fun_prop)
  rw [hleft,lintegral_prod (fun p : ℝ×UN 1=>f ((Real.sqrt p.1:ℂ)*un1Entry p.2)) hmd.aemeasurable,
    ← leadingParameter_normSq_law n]
  have hm : Measurable (fun t : ℝ=>∫⁻ z,f ((Real.sqrt t:ℂ)*un1Entry z) ∂unHaar 1) :=
    (show Measurable (fun p : ℝ×UN 1=>f ((Real.sqrt p.1:ℂ)*un1Entry p.2)) by
      exact hf.comp (by fun_prop)).lintegral_prod_right'
  rw [lintegral_map hm (by fun_prop)]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
