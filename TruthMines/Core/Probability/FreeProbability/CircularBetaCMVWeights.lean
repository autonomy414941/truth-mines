/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVHaarSynthesis
public import TruthMines.Core.Probability.FreeProbability.RectangularGaussianFrame
public import TruthMines.Core.Probability.FreeProbability.GaussianQuadraticCharacter
public import TruthMines.Core.Probability.GammaDirichlet
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Genuine Haar row weights and the Dirichlet law

The existing normalized Gaussian row-frame theorem and gamma-Dirichlet
radial transport give the actual squared endpoint coordinates of a Haar
unitary. We use the exact complex Gaussian radial characteristic
function, not an assumed polar density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal MatrixOrder ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.DirichletSimplex

private theorem unitGamma_character (t : ℝ) :
    charFun (gammaMeasure 1 1) t=(1-(t:ℂ)*Complex.I)⁻¹ := by
  rw [charFun_apply_real,gammaMeasure_positiveDensity]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · let a : ℂ := (t:ℂ)*I-1
    have ha : a.re<0 := by simp [a,Complex.mul_re]
    have he (x : ℝ) :
        (gammaPDFPositive 1 x).toReal • Complex.exp ((t:ℂ)*(x:ℂ)*I)=
          (Ioi (0:ℝ)).indicator (fun x : ℝ=>Complex.exp (a*(x:ℂ))) x := by
      by_cases hx : 0<x
      · rw [gammaPDFPositive_of_pos _ hx,Set.indicator_of_mem (show x∈Set.Ioi (0:ℝ) from hx)]
        simp only [show (1:ℝ)-1=0 by ring,Real.rpow_zero,one_mul,Real.Gamma_one,div_one,
          ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,← Complex.ofReal_exp,← Complex.exp_add]
        congr 1
        push_cast
        unfold a
        ring
        rw [Complex.exp_add]
      · simp [gammaPDFPositive,hx]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi ha,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    unfold a
    have hh : (t:ℂ)*I-1=-(1-(t:ℂ)*I) := by ring
    rw [hh,div_neg,neg_div,neg_neg,one_div]
  · exact measurable_gammaPDFPositive 1
  · filter_upwards [] with x
    unfold gammaPDFPositive
    split_ifs <;> simp [gammaPDF]

/-- The squared modulus of one actual standard complex Gaussian is
the unit-rate Gamma variable of shape one. -/
theorem complexGaussian_normSq_law :
    Measure.map Complex.normSq (cGaussian 1)=gammaMeasure 1 1 := by
  haveI := cGaussian_probability (v:=1) zero_lt_one
  haveI := isProbabilityMeasure_gammaMeasure (a:=1) (r:=1) zero_lt_one zero_lt_one
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),unitGamma_character]
  convert complexGaussianRadialCharacter t using 1
  congr 1
  funext z
  congr 1
  ring

theorem iidComplexGaussian_normSq_law (n : ℕ) :
    Measure.map (fun z : Fin n→ℂ=>fun i=>Complex.normSq (z i)) (iidComplexGaussian (Fin n))=
      Measure.pi (fun _ : Fin n=>gammaMeasure 1 1) := by
  haveI := cGaussian_probability (v:=1) zero_lt_one
  haveI : ∀ _ : Fin n,SigmaFinite (Measure.map Complex.normSq (cGaussian 1)) :=
    fun _=>inferInstance
  rw [iidComplexGaussian,Measure.pi_map_pi (fun _=>by fun_prop)]
  simp_rw [complexGaussian_normSq_law]

private theorem gammaLaw_ae_pos (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1,0<x := by
  rw [ae_iff,show {x : ℝ | ¬0<x}=Set.Iic 0 by ext x; simp,
    gammaMeasure_positiveDensity,withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic (fun x hx=>by simp [gammaPDFPositive,not_lt.mpr hx])

theorem dirichletLaw_supported {n : ℕ} (s : Fin (n+1)→ℝ) :
    ∀ᵐ u ∂dirichletLaw s,u∈openDirichletSimplex n := by
  rw [ae_iff,show {u : Fin n→ℝ | ¬u∈openDirichletSimplex n}=(openDirichletSimplex n)ᶜ by rfl,
    dirichletLaw,withDensity_apply _ (measurableSet_openDirichletSimplex _).compl]
  exact setLIntegral_eq_zero (measurableSet_openDirichletSimplex _).compl
    (fun u hu=>Set.indicator_of_notMem hu _)

/-- Normalize a nonnegative vector by the total mass and retain the
first n coordinates on the native Dirichlet simplex. -/
def normalizedPrefix {n : ℕ} (x : Fin (n+1)→ℝ) : Fin n→ℝ :=
  fun i=>x i.castSucc/(∑ j,x j)

@[fun_prop] theorem measurable_normalizedPrefix (n : ℕ) :
    Measurable (normalizedPrefix (n:=n)) := by unfold normalizedPrefix;fun_prop

private theorem dirichletRadial_sum {n : ℕ} (p : (Fin n→ℝ)×ℝ) :
    ∑ i,dirichletRadial p i=p.2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [dirichletRadial,Fin.snoc_castSucc,Fin.snoc_last,← Finset.mul_sum]
  ring

theorem gamma_normalizedPrefix_law {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    Measure.map normalizedPrefix (Measure.pi (fun i=>gammaMeasure (s i) 1))=dirichletLaw s := by
  have hS : 0<∑ i,s i := Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty
  haveI := dirichletLaw_probability s hs
  haveI := isProbabilityMeasure_gammaMeasure (a:=∑ i,s i) (r:=1) hS zero_lt_one
  rw [← gammaDirichlet_radialLaw s hs,Measure.map_map (measurable_normalizedPrefix n) (measurable_dirichletRadial n)]
  have he : normalizedPrefix ∘ dirichletRadial=ᵐ[(dirichletLaw s).prod (gammaMeasure (∑ i,s i) 1)] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (gammaLaw_ae_pos (∑ i,s i))] with p hp
    funext i
    change dirichletRadial p i.castSucc/(∑ j,dirichletRadial p j)=p.1 i
    rw [dirichletRadial_sum]
    simp [dirichletRadial,hp.ne']
  rw [Measure.map_congr he,Measure.map_fst_prod,measure_univ,one_smul]

theorem gamma_sum_law {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    Measure.map (fun x : Fin (n+1)→ℝ=>∑ i,x i) (Measure.pi (fun i=>gammaMeasure (s i) 1))=
      gammaMeasure (∑ i,s i) 1 := by
  haveI := dirichletLaw_probability s hs
  have hS : 0<∑ i,s i := Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty
  haveI := isProbabilityMeasure_gammaMeasure (a:=∑ i,s i) (r:=1) hS zero_lt_one
  rw [← gammaDirichlet_radialLaw s hs,Measure.map_map (by fun_prop) (measurable_dirichletRadial n)]
  change Measure.map (fun p=>(∑ i,dirichletRadial p i)) _=_
  simp_rw [dirichletRadial_sum]
  rw [Measure.map_snd_prod,measure_univ,one_smul]

private def rowWeightPrefix {n : ℕ} (W : Matrix (Fin 1) (Fin (n+1)) ℂ) : Fin n→ℝ :=
  fun i=>Complex.normSq (W 0 i.castSucc)

private theorem measurable_rowWeightPrefix (n : ℕ) : Measurable (rowWeightPrefix (n:=n)) := by
  unfold rowWeightPrefix
  fun_prop

private theorem normalizedRow_weights {n : ℕ} (W : Matrix (Fin 1) (Fin (n+1)) ℂ)
    (hW : (rectGram W).PosDef) :
    rowWeightPrefix (normalizedRectFrame W)=normalizedPrefix (fun i=>Complex.normSq (W 0 i)) := by
  let R := normalizedRectFrame W
  let c : ℂ := ((CFC.sqrt (rectGram W))⁻¹) 0 0
  have hr : R*Rᴴ=1 := normalizedRectFrame_orthonormal W hW
  have he (i : Fin (n+1)) : R 0 i=c*W 0 i := by
    simp [R,normalizedRectFrame,Matrix.mul_apply,Fin.sum_univ_one,c]
  have hs : ∑ i,Complex.normSq (R 0 i)=1 := by
    have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ=>A 0 0) hr
    rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] at h
    exact_mod_cast h
  simp_rw [he,map_mul,← Finset.mul_sum] at hs
  have hne : (∑ i,Complex.normSq (W 0 i))≠0 := by
    intro h
    rw [h,mul_zero] at hs
    norm_num at hs
  have hc : Complex.normSq c=1/(∑ i,Complex.normSq (W 0 i)) := (eq_div_iff hne).2 hs
  funext i
  change Complex.normSq (R 0 i.castSucc)=Complex.normSq (W 0 i.castSucc)/(∑ j,Complex.normSq (W 0 j))
  rw [he,map_mul,hc]
  ring

/-- The native squared first-row coordinates, omitting the final
coordinate recovered from the unit mass. -/
def haarWeightPrefix {n : ℕ} (U : UN (n+1)) : Fin n→ℝ :=
  fun i=>Complex.normSq (U.val 0 i.castSucc)

@[fun_prop] theorem measurable_haarWeightPrefix (n : ℕ) :
    Measurable (haarWeightPrefix (n:=n)) := by
  unfold haarWeightPrefix
  apply Measurable.of_eval
  intro i
  have hv : Measurable (fun U : UN (n+1)=>U.val) := continuous_subtype_val.measurable
  exact Complex.continuous_normSq.measurable.comp (hv.eval_matrix (i:=0) (j:=i.castSucc))

/-- The actual Haar row squared moduli are symmetric Dirichlet(1)
coordinates, for every positive rank. -/
theorem haarWeightPrefix_law (n : ℕ) :
    Measure.map (haarWeightPrefix (n:=n)) (unHaar (n+1))=
      dirichletLaw (fun _ : Fin (n+1)=>1) := by
  have hlin : (1:ℕ)≤n+1 := by omega
  have he : haarWeightPrefix (n:=n)=rowWeightPrefix ∘ (fun U : UN (n+1)=>firstRows hlin U.val) := rfl
  rw [he,← Measure.map_map (measurable_rowWeightPrefix n) (firstRows_measurable hlin),
    ← rectangularFrameLaw_haar hlin,rectangularFrameLaw,
    Measure.map_map (measurable_rowWeightPrefix n) (normalizedRectFrame_measurable 1 (n+1))]
  have hcongr : rowWeightPrefix ∘ normalizedRectFrame=ᵐ[rectangularGaussianLaw 1 (n+1)]
      (fun W=>normalizedPrefix (fun i=>Complex.normSq (W 0 i))) := by
    filter_upwards [rectangularGaussianLaw_ae_gram_posDef 1 (n+1) hlin] with W hW
    exact normalizedRow_weights W hW
  rw [Measure.map_congr hcongr]
  change Measure.map (normalizedPrefix ∘ (fun z : Fin (n+1)→ℂ=>fun i=>Complex.normSq (z i)) ∘
    (fun W : Matrix (Fin 1) (Fin (n+1)) ℂ=>W 0)) _=_
  rw [← Measure.map_map (measurable_normalizedPrefix n) (by fun_prop),
    ← Measure.map_map (by fun_prop : Measurable (fun z : Fin (n+1)→ℂ=>fun i=>Complex.normSq (z i))) (by fun_prop)]
  rw [rectangularGaussianLaw_rows]
  have hrow := (measurePreserving_piUnique (fun _ : Fin 1=>iidComplexGaussian (Fin (n+1)))).map_eq
  change Measure.map (fun W : Matrix (Fin 1) (Fin (n+1)) ℂ=>W 0)
    (Measure.pi (fun _ : Fin 1=>iidComplexGaussian (Fin (n+1))))=iidComplexGaussian (Fin (n+1)) at hrow
  calc
    _=Measure.map normalizedPrefix (Measure.map (fun z : Fin (n+1)→ℂ=>fun i=>Complex.normSq (z i)) (iidComplexGaussian (Fin (n+1)))) :=
      congrArg (fun μ : Measure (Fin (n+1)→ℂ)=>Measure.map normalizedPrefix
        (Measure.map (fun z : Fin (n+1)→ℂ=>fun i=>Complex.normSq (z i)) μ)) hrow
    _=_ := by rw [iidComplexGaussian_normSq_law,gamma_normalizedPrefix_law _ (fun _=>zero_lt_one)]



theorem haarWeight_sum {n : ℕ} (U : UN (n+1)) :
    ∑ i,Complex.normSq (U.val 0 i)=1 := by
  have hu : U.val*U.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>A 0 0) hu
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem haarWeightPrefix_ae_simplex (n : ℕ) :
    ∀ᵐ U ∂unHaar (n+1),haarWeightPrefix U∈openDirichletSimplex n := by
  have hp : MeasurePreserving (haarWeightPrefix (n:=n)) (unHaar (n+1)) (dirichletLaw (fun _ : Fin (n+1)=>1)) :=
    ⟨measurable_haarWeightPrefix n,haarWeightPrefix_law n⟩
  exact hp.quasiMeasurePreserving.ae (dirichletLaw_supported _)

theorem haarWeights_ae_positive (n : ℕ) :
    ∀ᵐ U ∂unHaar (n+1),∀ i,0<Complex.normSq (U.val 0 i) := by
  filter_upwards [haarWeightPrefix_ae_simplex n] with U h
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have hs:=haarWeight_sum U
    rw [Fin.sum_univ_castSucc] at hs
    change (∑ i,haarWeightPrefix U i)+Complex.normSq (U.val 0 (Fin.last n))=1 at hs
    exact by linarith [h.2]
  · exact h.1 j

theorem leadingParameter_ae_interior (n : ℕ) :
    ∀ᵐ U ∂unHaar (n+2),Complex.normSq (leadingParameter U)<1 := by
  filter_upwards [haarWeightPrefix_ae_simplex (n+1)] with U h
  have he : Complex.normSq (leadingParameter U)=haarWeightPrefix U 0 := by
    rw [leadingParameter,Complex.star_def,Complex.normSq_conj]
    rfl
  rw [he]
  apply lt_of_le_of_lt _ h.2
  exact Finset.single_le_sum (fun i _=>show 0≤haarWeightPrefix U i from Complex.normSq_nonneg _) (Finset.mem_univ (0 : Fin (n+1)))

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
