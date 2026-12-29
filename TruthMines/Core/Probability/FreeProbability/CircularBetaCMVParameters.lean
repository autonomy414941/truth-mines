/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVOrbital
public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVMarginal

/-! # Independent Haar Verblunsky parameters

The native finite CMV parameter map of a Haar unitary is a product of
independent complex disk laws with the terminal uniform circle law.
The Haar synthesis and spectral stabilizer conjugacy give the recursive
law without using an unproved Jacobian.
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

theorem endpointMoments_conj_extend {n : ℕ} (S : UN n) (U : UN (n+1)) :
    endpointMoments (headExtendU S*U*(headExtendU S)⁻¹).val=endpointMoments U.val := by
  funext k
  change ((headExtendU S*U*(headExtendU S)⁻¹)^k).val 0 0=(U^k).val 0 0
  rw [conj_pow,← headExtendU_inv]
  change (headExtend S.val*(U^k).val*headExtend (S⁻¹).val) 0 0=_
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem unitaryParameters_conj_extend {n : ℕ} (S : UN n) (U : UN (n+1)) :
    unitaryParameters (headExtendU S*U*(headExtendU S)⁻¹)=unitaryParameters U := by
  simp only [unitaryParameters,endpointMoments_conj_extend]

theorem unitaryParameters_nativeCMV {n : ℕ} (t : CMVParameterSpace n) :
    unitaryParameters (cmvUnitary t.val t.prop)=t :=
  recoverParameters_signature t

private theorem spectralTransform_first_column {n : ℕ} (d : CircleData (n+1))
    (W : UN (n+1)) (i : Fin (n+1)) :
    recoveredTransform d W i 0=(Pi.single 0 1 : Fin (n+1)→ℂ) i := by
  rw [recoveredTransform_apply]
  simp_rw [chi_zero,mul_one]
  change (W.val*ᵥendpointVector W) i=_
  have hW : W.val*W.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  rw [endpointVector,Matrix.mulVec_mulVec,hW,Matrix.one_mulVec]

/-- An actual unitary in the Haar orbital representation with distinct
nodes and positive endpoint weights is the native CMV matrix of its
recovered parameters, conjugated by a genuine endpoint stabilizer. -/
theorem orbital_cmv_stabilizer {n : ℕ} (W : UN (n+1)) (z : FullTorus (n+1))
    (hw : haarWeightPrefix W∈openDirichletSimplex n)
    (hz : Function.Injective (fun i=>un1Entry (z i))) :
    ∃ S : UN n,
      conjugationParam (W,z)=headExtendU S*
        cmvUnitary (unitaryParameters (conjugationParam (W,z))).val
          (unitaryParameters (conjugationParam (W,z))).prop*(headExtendU S)⁻¹ := by
  let d := circleDataOfSpectral (haarWeightPrefix W,z) hw hz
  have hweights (i : Fin (n+1)) : d.w i=Complex.normSq (endpointVector W i) := by
    change fullDirichletCoordinates (haarWeightPrefix W) i=_
    rw [fullWeights_haar,endpointVector_entry,Complex.star_def,Complex.normSq_conj]
  let R : UN (n+1) := ⟨recoveredTransform d W,recoveredTransform_unitary d W hweights⟩
  obtain ⟨S,hS⟩ := headExtend_of_first_column R
    (by simpa [R] using spectralTransform_first_column d W 0)
    (fun i=>by simpa [R] using spectralTransform_first_column d W i.succ)
  have hp : (unitaryParameters (conjugationParam (W,z))).val=verblunsky d := by
    rw [unitaryParameters_orbital]
    exact circleSpectralParameters_actual (haarWeightPrefix W,z) hw hz
  have hi : conjugationParam (W,z)*R=
      R*cmvUnitary (unitaryParameters (conjugationParam (W,z))).val
        (unitaryParameters (conjugationParam (W,z))).prop := by
    apply Subtype.ext
    change (W.val*Matrix.diagonal d.z*W.valᴴ)*recoveredTransform d W=
      recoveredTransform d W*cmvMatrix (unitaryParameters (conjugationParam (W,z))).val
    rw [hp]
    exact recoveredTransform_intertwines d W
  refine ⟨S,?_⟩
  rw [hS]
  have h := congrArg (fun A : UN (n+1)=>A*R⁻¹) hi
  simpa [mul_assoc] using h

theorem admissibleCMV_cons {n : ℕ} (a : ℂ) (ha : Complex.normSq a<1)
    (t : Fin (n+1)→ℂ) (ht : AdmissibleCMV t) :
    AdmissibleCMV (Fin.cons a t) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i=>?_) i
    · intro _
      exact ha
    · intro hi
      exact ht.interior i (by simp [Fin.val_succ] at hi;omega)
  · intro i
    refine Fin.cases ?_ (fun i=>?_) i
    · intro hi
      have hh : n+2≤1 := by simpa using hi
      omega
    · intro hi
      exact ht.terminal i (by simp [Fin.val_succ] at hi;omega)

/-- Native CMV parameters are prepended by the genuine first-column
Haar synthesis, once the smaller unitary has been written in its
actual endpoint stabilizer coordinates. -/
theorem synthesizeHaar_parameters_cons {n : ℕ} (U : UN (n+2))
    (ha : Complex.normSq (leadingParameter U)<1) (V : UN (n+1))
    (t : CMVParameterSpace n) (S : UN n)
    (hV : V=headExtendU S*cmvUnitary t.val t.prop*(headExtendU S)⁻¹) :
    (unitaryParameters (synthesizeHaar (U,V))).val=Fin.cons (leadingParameter U) t.val := by
  let Q := tailSectionU U ha
  let T := thetaU U ha
  let C := cmvUnitary t.val t.prop
  let L : UN (n+1) := ⟨cmvBlock t.val 0,cmvBlock_unitary _ t.prop 0 (by norm_num)⟩
  let M : UN (n+1) := ⟨cmvBlock t.val 1,cmvBlock_unitary _ t.prop 1 (by norm_num)⟩
  let B := headExtendU (headExtendU S)
  let Tcons : CMVParameterSpace (n+1) :=
    ⟨Fin.cons (leadingParameter U) t.val,admissibleCMV_cons _ ha _ t.prop⟩
  have hC : C=L*M := rfl
  have htB : T*B=B*T := Subtype.ext (headTheta_commute_doubleExtend _ _)
  have htM : T*headExtendU M=headExtendU M*T :=
    Subtype.ext (headTheta_commute_tail_odd _ _)
  have h1 : synthesizeHaar (U,V)=headExtendU Q*(T*headExtendU V)*(headExtendU Q)⁻¹ := by
    rw [synthesizeHaar_formula U ha]
    simp [columnSynthesisSection,Q,T,mul_assoc]
  have h2 : T*headExtendU V=B*(T*headExtendU C)*B⁻¹ := by
    rw [hV,headExtendU_mul,headExtendU_mul,headExtendU_inv]
    change T*(B*headExtendU C*B⁻¹)=_
    calc
      _=(T*B)*headExtendU C*B⁻¹ := by simp [mul_assoc]
      _=(B*T)*headExtendU C*B⁻¹ := by rw [htB]
      _=_ := by simp [mul_assoc]
  have h3 : cmvUnitary Tcons.val Tcons.prop=
      headExtendU M*(T*headExtendU C)*(headExtendU M)⁻¹ := by
    have h : cmvUnitary Tcons.val Tcons.prop=T*headExtendU (M*L) :=
      Subtype.ext (cmvMatrix_cons (leadingParameter U) t.val)
    rw [h,hC,headExtendU_mul,headExtendU_mul]
    calc
      _=T*(headExtendU M*headExtendU L) := rfl
      _=(T*headExtendU M)*headExtendU L := by simp [mul_assoc]
      _=(headExtendU M*T)*headExtendU L := by rw [htM]
      _=_ := by simp [mul_assoc]
  have hparams : unitaryParameters (T*headExtendU C)=Tcons := by
    have h := congrArg unitaryParameters h3
    rw [unitaryParameters_nativeCMV,unitaryParameters_conj_extend] at h
    exact h.symm
  rw [h1,unitaryParameters_conj_extend,h2]
  change (unitaryParameters (headExtendU (headExtendU S)*(T*headExtendU C)*
    (headExtendU (headExtendU S))⁻¹)).val=_
  rw [unitaryParameters_conj_extend,hparams]

/-- Independent circular ensemble coefficients in the standard
radial convention: shape parameter s=β/2. The terminal coefficient
has the actual rank-one Haar circle law. -/
def circularCMVParameterLaw (s : ℝ) : (n : ℕ)→Measure (Fin (n+1)→ℂ)
  | 0=>Measure.map (fun z : UN 1=>fun _ : Fin 1=>un1Entry z) (unHaar 1)
  | n+1=>Measure.map (fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ))
      ((complexDiskLaw (s*(n+1))).prod (circularCMVParameterLaw s n))

/-- Measurability of prepending one coefficient to a finite vector. -/
theorem measurable_consCoefficients (n : ℕ) :
    Measurable (fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun i=>?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop

theorem circularCMVParameterLaw_probability (s : ℝ) (hs : 0<s) (n : ℕ) :
    IsProbabilityMeasure (circularCMVParameterLaw s n) := by
  induction n with
  | zero =>
    unfold circularCMVParameterLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun z : UN 1=>fun _ : Fin 1=>un1Entry z) _)).2 inferInstance
  | succ n ih =>
    haveI := ih
    haveI := complexDiskLaw_probability (s*(n+1)) (by positivity)
    rw [circularCMVParameterLaw]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_consCoefficients n).aemeasurable).2 inferInstance

private theorem unitaryParameters_rank_one (U : UN 1) :
    (unitaryParameters (n:=0) U).val=fun _=>un1Entry U⁻¹ := by
  let a : Fin 1→ℂ := fun _=>un1Entry U⁻¹
  have ha : AdmissibleCMV a := by
    constructor
    · intro i h
      omega
    · intro i _
      simp [a,Complex.normSq_eq_norm_sq,un1Entry_norm]
  let t : CMVParameterSpace 0 := ⟨a,ha⟩
  have hU : U=cmvUnitary a ha := by
    apply Subtype.ext
    change U.val=cmvMatrix a
    ext i j
    fin_cases i
    fin_cases j
    simp [cmvMatrix,cmvBlock,Matrix.mul_apply,a,un1Entry,Matrix.conjTranspose_apply]
  change (unitaryParameters U).val=t.val
  rw [hU]
  exact congrArg Subtype.val (unitaryParameters_nativeCMV t)

private theorem measurable_rawUnitaryParameters (n : ℕ) :
    Measurable (fun U : UN (n+1)=>(unitaryParameters U).val) :=
  measurable_subtype_coe.comp (measurable_unitaryParameters n)

private theorem synthesizeParameters_ae (n : ℕ) :
    ∀ᵐ p ∂(unHaar (n+2)).prod (unHaar (n+1)),
      (unitaryParameters (synthesizeHaar p)).val=
        Fin.cons (leadingParameter p.1) (unitaryParameters p.2).val := by
  haveI := cueLaw_probability (N:=n+1)
  let μ := (unHaar (n+2)).prod ((unHaar (n+1)).prod (cueLaw (n+1)))
  let F : UN (n+2)×(UN (n+1)×FullTorus (n+1))→UN (n+2)×UN (n+1) :=
    Prod.map id conjugationParam
  have hF : Measurable F := measurable_id.prodMap continuous_conjugationParam.measurable
  have hmap : Measure.map F μ=(unHaar (n+2)).prod (unHaar (n+1)) := by
    dsimp only [F,μ]
    rw [← Measure.map_prod_map _ _ measurable_id continuous_conjugationParam.measurable,
      Measure.map_id,← unHaar_eq_cue_orbital]
  rw [← hmap]
  apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
    ((measurable_rawUnitaryParameters (n+1)).comp (measurable_synthesizeHaar n))
    ((measurable_consCoefficients n).comp
      (((continuous_leadingParameter n).measurable.comp measurable_fst).prodMk
        ((measurable_rawUnitaryParameters n).comp measurable_snd))))).2
  change ∀ᵐ p ∂μ,_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (leadingParameter_ae_interior n),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (haarWeightPrefix_ae_simplex n)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (cueLaw_ae_distinct_nodes n))]
      with p ha hw hz
  obtain ⟨S,hS⟩ := orbital_cmv_stabilizer p.2.1 p.2.2 hw hz
  exact synthesizeHaar_parameters_cons p.1 ha (conjugationParam p.2)
    (unitaryParameters (conjugationParam p.2)) S hS

/-- Killip–Nenciu's exact independent complex Verblunsky coordinates
under the genuine Haar unitary measure (β=2). -/
theorem haar_unitaryParameters_law (n : ℕ) :
    Measure.map (fun U : UN (n+1)=>(unitaryParameters U).val) (unHaar (n+1))=
      circularCMVParameterLaw 1 n := by
  induction n with
  | zero =>
    simp_rw [unitaryParameters_rank_one]
    rw [circularCMVParameterLaw]
    apply Measure.ext_of_lintegral
    intro f hf
    have hm : Measurable (fun z : UN 1=>fun _ : Fin 1=>un1Entry z) := by
      apply Measurable.of_eval
      intro _
      exact continuous_un1Entry.measurable
    have hm' : Measurable (fun U : UN 1=>fun _ : Fin 1=>un1Entry U⁻¹) :=
      hm.comp measurable_inv
    rw [lintegral_map hf hm',lintegral_map hf hm]
    exact lintegral_inv_eq_self (fun z : UN 1=>f (fun _ : Fin 1=>un1Entry z))
  | succ n ih =>
    rw [← synthesizeHaar_law n (leadingParameter_ae_interior n),
      Measure.map_map (measurable_rawUnitaryParameters (n+1)) (measurable_synthesizeHaar n)]
    have he := synthesizeParameters_ae n
    change Measure.map (fun p : UN (n+2)×UN (n+1)=>(unitaryParameters (synthesizeHaar p)).val) _=_
    rw [Measure.map_congr he]
    change Measure.map ((fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ)) ∘
      Prod.map leadingParameter (fun U : UN (n+1)=>(unitaryParameters U).val)) _=_
    rw [← Measure.map_map (measurable_consCoefficients n) (by fun_prop),
      ← Measure.map_prod_map _ _ (continuous_leadingParameter n).measurable (measurable_rawUnitaryParameters n),
      leadingParameter_diskLaw,ih,circularCMVParameterLaw,one_mul]

/-- The individual complex Verblunsky marginals in the circular beta
model, with the terminal Haar phase. -/
def circularCMVParameterMarginal (s : ℝ) (n : ℕ) (i : Fin (n+1)) : Measure ℂ :=
  if i.val<n then complexDiskLaw (s*(n-i.val:ℕ))
  else Measure.map un1Entry (unHaar 1)

theorem circularCMVParameterMarginal_probability (s : ℝ) (hs : 0<s) (n : ℕ) (i : Fin (n+1)) :
    IsProbabilityMeasure (circularCMVParameterMarginal s n i) := by
  unfold circularCMVParameterMarginal
  split_ifs with h
  · exact complexDiskLaw_probability _ (mul_pos hs (by exact_mod_cast Nat.sub_pos_of_lt h))
  · exact (Measure.isProbabilityMeasure_map_iff continuous_un1Entry.measurable.aemeasurable).2 inferInstance

/-- The recursively defined parameter law is the actual finite product
of the individual disk and terminal circle laws, so the complex
coefficients themselves are independent. -/
theorem circularCMVParameterLaw_eq_pi (s : ℝ) (hs : 0<s) (n : ℕ) :
    circularCMVParameterLaw s n=Measure.pi (circularCMVParameterMarginal s n) := by
  haveI (m : ℕ) (i : Fin (m+1)) := circularCMVParameterMarginal_probability s hs m i
  induction n with
  | zero =>
    symm
    apply Measure.pi_eq
    intro A hA
    have hm : Measurable (fun z : UN 1=>fun _ : Fin 1=>un1Entry z) := by
      apply Measurable.of_eval
      intro _
      exact continuous_un1Entry.measurable
    rw [circularCMVParameterLaw,Measure.map_apply hm (MeasurableSet.univ_pi hA),Fin.prod_univ_one]
    have he : (fun z : UN 1=>fun _ : Fin 1=>un1Entry z) ⁻¹' (univ.pi A)=un1Entry ⁻¹' A 0 := by
      ext z
      simp [Set.mem_univ_pi,Fin.forall_fin_one]
    rw [he,circularCMVParameterMarginal]
    simp [Measure.map_apply continuous_un1Entry.measurable (hA 0)]
  | succ n ih =>
    haveI := circularCMVParameterLaw_probability s hs n
    symm
    apply Measure.pi_eq
    intro A hA
    rw [circularCMVParameterLaw,Measure.map_apply (measurable_consCoefficients n) (MeasurableSet.univ_pi hA),
      Fin.prod_univ_succ]
    have he : (fun p : ℂ×(Fin (n+1)→ℂ)=>(Fin.cons p.1 p.2 : Fin (n+2)→ℂ)) ⁻¹' (univ.pi A)=
        (A 0) ×ˢ (univ.pi (fun i=>A i.succ)) := by
      ext p
      simp [Set.mem_univ_pi,Fin.forall_fin_succ]
    rw [he,Measure.prod_prod,ih,Measure.pi_pi]
    have hzero : circularCMVParameterMarginal s (n+1) 0=complexDiskLaw (s*(n+1)) := by
      simp [circularCMVParameterMarginal]
    have htail (i : Fin (n+1)) : circularCMVParameterMarginal s (n+1) i.succ=circularCMVParameterMarginal s n i := by
      simp [circularCMVParameterMarginal,Fin.val_succ]
    rw [hzero]
    simp_rw [htail]

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
