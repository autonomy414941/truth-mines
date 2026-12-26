/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.OrbitalLaw
public import TruthMines.Core.Probability.FreeProbability.HermitianWeyl
public import TruthMines.Core.Probability.FreeProbability.WishartEigenvalueIntegral
public import TruthMines.Core.Probability.FreeProbability.HermitianCongruence
public import TruthMines.Core.Probability.FreeProbability.HermitianGamma
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The genuine Haar-unitary Cayley transform and Hermitian Cauchy ensemble -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Complex Set Finset Matrix
open scoped ENNReal NNReal Real
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
namespace TruthMines.Core.Probability.GaussianSpectral

private theorem scaled_arctan_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ=>2*Real.arctan x) (2/(1+x^2)) x := by
  simpa [div_eq_mul_inv,one_div, mul_comm] using (Real.hasDerivAt_arctan x).const_mul 2

private theorem scaled_arctan_range : Set.range (fun x : ℝ=>2*Real.arctan x)=Ioo (-Real.pi) Real.pi := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩
  · rintro ⟨hy1,hy2⟩
    refine ⟨Real.tan (y/2),?_⟩
    change 2*Real.arctan (Real.tan (y/2))=y
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

private theorem scaled_arctan_image_preimage (s : Set ℝ) :
    (fun x : ℝ=>2*Real.arctan x) '' ((fun x : ℝ=>2*Real.arctan x) ⁻¹' s)=s∩Ioo (-Real.pi) Real.pi := by
  rw [Set.image_preimage_eq_inter_range,scaled_arctan_range]

private theorem cauchyPDF_standard (x : ℝ) :
    cauchyPDF 0 1 x=ENNReal.ofReal ((Real.pi*(1+x^2))⁻¹) := by
  unfold cauchyPDF cauchyPDFReal
  simp only [sub_zero,NNReal.coe_one,one_pow,mul_one]
  rw [mul_inv,(add_comm (x^2) 1)]

/-- The normalized Cauchy probability has a uniform angular image. -/
theorem cauchyMeasure_scaled_arctan :
    Measure.map (fun x : ℝ=>2*Real.arctan x) (cauchyMeasure 0 1)=
      ENNReal.ofReal ((2*Real.pi)⁻¹) • (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi) := by
  have hf : Continuous (fun x : ℝ=>2*Real.arctan x) := continuous_const.mul Real.continuous_arctan
  have hi : Function.Injective (fun x : ℝ=>2*Real.arctan x) := by
    intro x y h
    apply Real.arctan_injective
    linarith
  ext s hs
  rw [Measure.map_apply hf.measurable hs,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    withDensity_apply _ (hf.measurable hs),Measure.smul_apply,Measure.restrict_apply hs,
    ← scaled_arctan_image_preimage]
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (hf.measurable hs)
    (fun x _=>(scaled_arctan_deriv x).hasDerivWithinAt) hi.injOn (fun _=> (1:ℝ≥0∞))
  simp only [mul_one,setLIntegral_one,MeasurableSet.univ,Measure.restrict_apply_univ] at hj
  rw [hj,smul_eq_mul,← lintegral_const_mul'' _ (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [cauchyPDF_standard,abs_of_pos (by positivity : 0<2/(1+x^2)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero,show 1+x^2≠0 by positivity]
  <;> ring

local instance : Fact (0<(2*Real.pi:ℝ)) := ⟨by positivity⟩

def angleUnitary (t : AddCircle (2*Real.pi)) : UN 1 :=
  un1Scalar (Circle.norm_coe (AddCircle.toCircle t))

theorem angleUnitary_add (x y : AddCircle (2*Real.pi)) :
    angleUnitary (x+y)=angleUnitary x*angleUnitary y := by
  apply entry_injective
  simp [angleUnitary,un1Entry_scalar,un1Entry_mul,AddCircle.toCircle_add]

theorem continuous_angleUnitary : Continuous angleUnitary :=
  continuous_un1Scalar (continuous_subtype_val.comp AddCircle.continuous_toCircle) _

theorem angleUnitary_surjective : Function.Surjective angleUnitary := by
  intro u
  let z : Circle:=⟨un1Entry u,mem_sphere_zero_iff_norm.mpr (un1Entry_norm u)⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)).surjective z
  refine ⟨t,entry_injective ?_⟩
  change un1Entry (un1Scalar (Circle.norm_coe (AddCircle.toCircle t)))=un1Entry u
  rw [un1Entry_scalar,← AddCircle.homeomorphCircle_apply (by positivity),ht]

theorem angleUnitary_measurePreserving :
    MeasurePreserving angleUnitary AddCircle.haarAddCircle (unHaar 1) := by
  let μ := Measure.map angleUnitary AddCircle.haarAddCircle
  have hp : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [Measure.map_apply continuous_angleUnitary.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  letI : IsProbabilityMeasure μ := hp
  have hleft : Measure.IsMulLeftInvariant μ := by
    constructor
    intro g
    obtain ⟨t,rfl⟩ := angleUnitary_surjective g
    dsimp [μ]
    have hm : Measurable (fun x : UN 1=>angleUnitary t*x) := (continuous_const.mul continuous_id).measurable
    have hn : Measurable (fun x : AddCircle (2*Real.pi)=>t+x) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hm continuous_angleUnitary.measurable,
      show (fun x=>angleUnitary t*x) ∘ angleUnitary=angleUnitary ∘ (fun x=>t+x) by
        funext x; exact (angleUnitary_add t x).symm,
      ← Measure.map_map continuous_angleUnitary.measurable hn,
      (measurePreserving_add_left AddCircle.haarAddCircle t).map_eq]
  haveI := hleft
  have he := Measure.isMulLeftInvariant_eq_smul μ (unHaar 1)
  have hc : (Measure.haarScalarFactor μ (unHaar 1) : ℝ≥0∞)=1 := by
    have hu := congrArg (fun m : Measure (UN 1)=>m univ) he
    simpa using hu.symm
  refine ⟨continuous_angleUnitary.measurable,?_⟩
  change μ=unHaar 1
  have hcr : Measure.haarScalarFactor μ (unHaar 1)=1 := by exact_mod_cast hc
  rw [he,hcr,one_smul]

theorem cauchyMeasure_quotient_angle :
    Measure.map (fun x : ℝ=>((2*Real.arctan x : ℝ):AddCircle (2*Real.pi))) (cauchyMeasure 0 1)=
      AddCircle.haarAddCircle := by
  have hmk := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  have hf : Continuous (fun x : ℝ=>2*Real.arctan x) := continuous_const.mul Real.continuous_arctan
  rw [show (fun x : ℝ=>((2*Real.arctan x : ℝ):AddCircle (2*Real.pi)))=
      (fun t : ℝ=>(t:AddCircle (2*Real.pi))) ∘ (fun x : ℝ=>2*Real.arctan x) by rfl,
    ← Measure.map_map hmk.measurable hf.measurable,cauchyMeasure_scaled_arctan,
    Measure.map_smul _ hmk.measurable.aemeasurable,restrict_Ioo_eq_restrict_Ioc]
  rw [show (-Real.pi+2*Real.pi)=Real.pi by ring] at hmk
  rw [hmk.map_eq,AddCircle.volume_eq_smul_haarAddCircle,smul_smul,← ENNReal.ofReal_mul (by positivity)]
  have he : (2*Real.pi)⁻¹*(2*Real.pi)=1 := inv_mul_cancel₀ (by positivity)
  rw [he,ENNReal.ofReal_one,one_smul]


def scalarCayleyChart (x : ℝ) : UN 1 := angleUnitary ((2*Real.arctan x : ℝ):AddCircle (2*Real.pi))

theorem continuous_scalarCayleyChart : Continuous scalarCayleyChart :=
  continuous_angleUnitary.comp ((AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_const.mul Real.continuous_arctan))

theorem scalarCayleyChart_measurePreserving :
    MeasurePreserving scalarCayleyChart (cauchyMeasure 0 1) (unHaar 1) := by
  have h : MeasurePreserving (fun x : ℝ=>((2*Real.arctan x : ℝ):AddCircle (2*Real.pi))) (cauchyMeasure 0 1)
      AddCircle.haarAddCircle :=
    ⟨((AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_const.mul Real.continuous_arctan)).measurable,cauchyMeasure_quotient_angle⟩
  exact angleUnitary_measurePreserving.comp h

theorem scalarCayleyChart_entry (x : ℝ) :
    un1Entry (scalarCayleyChart x)=(1+Complex.I*x)/(1-Complex.I*x) := by
  unfold scalarCayleyChart angleUnitary
  rw [un1Entry_scalar,AddCircle.toCircle_apply_mk,div_self (by positivity : 2*Real.pi≠0),one_mul,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have hs : Real.sqrt (1+x^2)≠0 := by positivity
  have hs2 : (Real.sqrt (1+x^2))^2=1+x^2 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp only [mul_zero,zero_mul,sub_zero,add_zero]
    rw [Real.cos_two_mul,Real.cos_arctan]
    simp only [Complex.div_re,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.one_im,Complex.mul_im,Complex.add_im,Complex.sub_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero,zero_sub,Complex.normSq_apply]
    field_simp [hs,show 1+x^2≠0 by positivity]
    nlinarith [hs2]
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    simp only [Complex.div_im,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.one_im,Complex.mul_im,Complex.add_im,Complex.sub_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero,zero_sub,Complex.normSq_apply]
    field_simp [hs,show 1+x^2≠0 by positivity]
    rw [hs2]
    ring

private theorem scalarCayleyChart_deno (x : ℝ) : 1-Complex.I*x≠0 := by
  intro h
  have hc := congrArg Complex.re h
  simp at hc

theorem scalarCayleyChart_one_add_ne_zero (x : ℝ) : 1+un1Entry (scalarCayleyChart x)≠0 := by
  rw [scalarCayleyChart_entry,show 1+(1+Complex.I*x)/(1-Complex.I*x)=2/(1-Complex.I*x) by
    field_simp [scalarCayleyChart_deno x]; ring]
  exact div_ne_zero (by norm_num) (scalarCayleyChart_deno x)

theorem scalarCayleyChart_inverse (x : ℝ) :
    Complex.I*(1-un1Entry (scalarCayleyChart x))/(1+un1Entry (scalarCayleyChart x))=(x:ℂ) := by
  rw [scalarCayleyChart_entry]
  field_simp [scalarCayleyChart_deno x]
  ring_nf
  rw [Complex.I_sq]
  ring


variable {N : ℕ}

def cayleyTorus (x : Fin N→ℝ) : FullTorus N := fun i=>scalarCayleyChart (x i)

abbrev cauchySpectralBase (N : ℕ) : Measure (Fin N→ℝ) := Measure.pi fun _=>cauchyMeasure 0 1

theorem cayleyTorus_measurePreserving :
    MeasurePreserving (cayleyTorus (N:=N)) (cauchySpectralBase N) (fullHaar N) :=
  measurePreserving_pi _ _ (fun _=>scalarCayleyChart_measurePreserving)

private theorem scalarCayleyChart_entry_tilt (x : ℝ) :
    un1Entry (scalarCayleyChart x)=2*wishartTilt x-1 := by
  rw [scalarCayleyChart_entry]
  unfold wishartTilt
  rw [mul_comm (x:ℂ) Complex.I]
  field_simp [scalarCayleyChart_deno x]
  ring

theorem cayleyTorus_vandermonde (x : Fin N→ℝ) :
    (Matrix.vandermonde fun i=>un1Entry (cayleyTorus x i)).det=
      ((2:ℂ)*I)^(N*(N-1)/2)*(Matrix.vandermonde fun i=>(x i:ℂ)).det*
        ∏ i,wishartTilt (x i)^(N-1) := by
  rw [show (fun i=>un1Entry (cayleyTorus x i))=fun i=>2*wishartTilt (x i)-1 by
    funext i; exact scalarCayleyChart_entry_tilt (x i),Matrix.det_vandermonde_sub]
  have he : (Matrix.vandermonde fun i=>(2:ℂ)*wishartTilt (x i)).det=
      (2:ℂ)^(N*(N-1)/2)*(Matrix.vandermonde fun i=>wishartTilt (x i)).det := by
    rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
    simp only [← mul_sub]
    simp_rw [Finset.prod_mul_distrib]
    rw [fin_pair_const]
  rw [he,wishartTilt_vandermonde,mul_pow]
  ring

private theorem wishartTilt_normSq (x : ℝ) :
    Complex.normSq (wishartTilt x)=(1+x^2)⁻¹ := by
  unfold wishartTilt
  rw [Complex.normSq_inv,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem normSq_vandermonde_real (x : Fin N→ℝ) :
    Complex.normSq ((Matrix.vandermonde fun i=>(x i:ℂ)).det)=vandermondeWeight x := by
  have he : (Matrix.vandermonde fun i=>(x i:ℂ))=(Matrix.vandermonde x).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.vandermonde]
  rw [he]
  change Complex.normSq ((Complex.ofRealHom.mapMatrix (Matrix.vandermonde x)).det)=_
  rw [← RingHom.map_det]
  change Complex.normSq (((Matrix.vandermonde x).det:ℝ):ℂ)=_
  rw [Complex.normSq_ofReal]
  simp [vandermondeWeight,pow_two]

theorem cayleyTorus_cueDensity (x : Fin N→ℝ) :
    cueDensity N (cayleyTorus x)=
      (4:ℝ)^(N*(N-1)/2)*vandermondeWeight x*
        (∏ i,(1+(x i)^2)⁻¹^(N-1))/N.factorial := by
  rw [cueDensity,← Complex.normSq_eq_norm_sq,cayleyTorus_vandermonde]
  simp only [map_mul,map_pow,map_prod,normSq_vandermonde_real,wishartTilt_normSq,Complex.normSq_I,mul_one]
  norm_num [Complex.normSq_apply]

def cauchyEigenvalueDensity (N : ℕ) (x : Fin N→ℝ) : ℝ :=
  ((4:ℝ)^(N*(N-1)/2)/((N.factorial:ℝ)*Real.pi^N))*vandermondeWeight x*
    ∏ i,(1+(x i)^2)⁻¹^N

def cauchyEigenvalueLaw (N : ℕ) : Measure (Fin N→ℝ) :=
  (volume : Measure (Fin N→ℝ)).withDensity (fun x=>ENNReal.ofReal (cauchyEigenvalueDensity N x))

private theorem cauchySpectralBase_lebesgue :
    cauchySpectralBase N=(volume : Measure (Fin N→ℝ)).withDensity (fun x=>∏ i : Fin N,cauchyPDF 0 1 (x i)) := by
  let f : Fin N→ℝ→ℝ≥0∞ := fun _=>cauchyPDF 0 1
  have hf (i : Fin N) : Measurable (f i) := measurable_cauchyPDF _ _
  have hs (i : Fin N) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    rw [← cauchyMeasure_of_scale_ne_zero _ one_ne_zero]
    infer_instance
  simpa only [f,cauchySpectralBase,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,volume_pi]
    using (@finite_pi_withDensity (Fin N) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hs)

theorem cauchyEigenvalueLaw_weighted [NeZero N] :
    cauchyEigenvalueLaw N=(cauchySpectralBase N).withDensity (fun x=>ENNReal.ofReal (cueDensity N (cayleyTorus x))) := by
  have hm : Measurable (fun x : Fin N→ℝ=>∏ i : Fin N,cauchyPDF 0 1 (x i)) :=
    Finset.measurable_prod _ (fun i _=>(measurable_cauchyPDF _ _).comp (measurable_pi_apply i))
  have hd : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (cueDensity N (cayleyTorus x))) :=
    ENNReal.measurable_ofReal.comp (continuous_cueDensity.measurable.comp cayleyTorus_measurePreserving.measurable)
  rw [cauchySpectralBase_lebesgue,← withDensity_mul _ hm hd]
  unfold cauchyEigenvalueLaw
  congr 1
  funext x
  change ENNReal.ofReal (cauchyEigenvalueDensity N x)=
    (∏ i : Fin N,cauchyPDF 0 1 (x i))*ENNReal.ofReal (cueDensity N (cayleyTorus x))
  simp_rw [cauchyPDF_standard]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>inv_nonneg.mpr (by positivity : 0≤Real.pi*(1+x i^2))),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>inv_nonneg.mpr (by positivity))]
  congr 1
  rw [cayleyTorus_cueDensity]
  simp only [mul_inv,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hp : (∏ i : Fin N,(1+(x i)^2)⁻¹^N)=
      (∏ i : Fin N,(1+(x i)^2)⁻¹^(N-1))*(∏ i : Fin N,(1+(x i)^2)⁻¹) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_succ,show N-1+1=N by have := NeZero.pos N; omega]
  rw [cauchyEigenvalueDensity,hp,div_eq_mul_inv,mul_inv,inv_pow]
  ring

theorem cauchyEigenvalueLaw_map_cue [NeZero N] :
    Measure.map (cayleyTorus (N:=N)) (cauchyEigenvalueLaw N)=cueLaw N := by
  rw [cauchyEigenvalueLaw_weighted,cueLaw]
  exact (measurePreserving_withDensity_pullback
    cayleyTorus_measurePreserving (ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable)).map_eq


/-- The genuine Cayley transform of a unitary matrix, defined with the
native nonsingular inverse; the pole set has Haar probability zero. -/
def matrixCayley (U : UN N) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • ((1-U.val)*(1+U.val)⁻¹)

theorem matrixCayley_measurable : Measurable (matrixCayley (N:=N)) := by
  unfold matrixCayley
  have hv : Measurable (fun U : UN N=>U.val) := continuous_subtype_val.measurable
  have hc : Measurable (fun _ : UN N=>Complex.I) := measurable_const
  exact hc.smul ((measurable_const.sub hv).mul
    ((matrix_inv_measurable N).comp (measurable_const.add hv)))

theorem matrixCayley_orbital (x : Fin N→ℝ) (u : UN N) :
    matrixCayley (conjugationParam (u,cayleyTorus x))=orbitalDiagonal x u := by
  let z : Fin N→ℂ := fun i=>un1Entry (cayleyTorus x i)
  let D := Matrix.diagonal z
  let P := Matrix.diagonal (fun i=>(1+z i))
  let Q := Matrix.diagonal (fun i=>(1+z i)⁻¹)
  let R := Matrix.diagonal (fun i=>(1-z i))
  have hU : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  have hV : u.valᴴ*u.val=1 := Matrix.UnitaryGroup.star_mul_self u
  have hC : (conjugationParam (u,cayleyTorus x)).val=u.val*D*u.valᴴ := rfl
  have hP : (1:Matrix (Fin N) (Fin N) ℂ)+u.val*D*u.valᴴ=u.val*P*u.valᴴ := by
    have hp : 1+D=P := by
      dsimp [P,D]
      rw [← Matrix.diagonal_one,← Matrix.diagonal_add]
    rw [← hp]
    calc
      _ = u.val*1*u.valᴴ+u.val*D*u.valᴴ := by rw [mul_one,hU]
      _ = _ := by noncomm_ring
  have hR : (1:Matrix (Fin N) (Fin N) ℂ)-u.val*D*u.valᴴ=u.val*R*u.valᴴ := by
    have hr : 1-D=R := by
      dsimp [R,D]
      rw [← Matrix.diagonal_one,← Matrix.diagonal_sub]
    rw [← hr]
    calc
      _ = u.val*1*u.valᴴ-u.val*D*u.valᴴ := by rw [mul_one,hU]
      _ = _ := by noncomm_ring
  have hPQ : P*Q=1 := by
    dsimp [P,Q]
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (scalarCayleyChart_one_add_ne_zero (x i))
  have hInv : (u.val*P*u.valᴴ)⁻¹=u.val*Q*u.valᴴ := by
    apply Matrix.inv_eq_right_inv
    calc
      _=u.val*P*(u.valᴴ*u.val)*Q*u.valᴴ := by noncomm_ring
      _=1 := by rw [hV,mul_one,Matrix.mul_assoc u.val P Q,hPQ,mul_one,hU]
  unfold matrixCayley
  rw [hC,hP,hR,hInv]
  have he : (u.val*R*u.valᴴ)*(u.val*Q*u.valᴴ)=u.val*(R*Q)*u.valᴴ := by
    calc
      _=u.val*R*(u.valᴴ*u.val)*Q*u.valᴴ := by noncomm_ring
      _=_ := by rw [hV,mul_one,Matrix.mul_assoc u.val R Q]
  rw [he,← smul_mul_assoc,← mul_smul_comm]
  unfold orbitalDiagonal
  congr 2
  dsimp [R,Q]
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
  unfold realDiagonal
  congr 1
  funext i
  change I*((1-z i)*(1+z i)⁻¹)=(x i:ℂ)
  rw [← mul_assoc,← div_eq_mul_inv]
  exact scalarCayleyChart_inverse (x i)


theorem cauchyEigenvalueLaw_probability [NeZero N] : IsProbabilityMeasure (cauchyEigenvalueLaw N) := by
  haveI := cueLaw_probability (N:=N)
  have h := congrArg (fun μ : Measure (FullTorus N)=>μ Set.univ) (cauchyEigenvalueLaw_map_cue (N:=N))
  rw [Measure.map_apply cayleyTorus_measurePreserving.measurable MeasurableSet.univ,preimage_univ] at h
  exact ⟨h.trans (measure_univ (μ:=cueLaw N))⟩

theorem unHaar_eq_cauchy_orbital [NeZero N] :
    unHaar N=Measure.map (fun p : (Fin N→ℝ)×UN N=>conjugationParam (p.2,cayleyTorus p.1))
      ((cauchyEigenvalueLaw N).prod (unHaar N)) := by
  haveI := cauchyEigenvalueLaw_probability (N:=N)
  have hp := Measure.map_prod_map (unHaar N) (cauchyEigenvalueLaw N) measurable_id
    (cayleyTorus_measurePreserving (N:=N)).measurable
  rw [Measure.map_id,cauchyEigenvalueLaw_map_cue] at hp
  nth_rewrite 1 [unHaar_eq_cue_orbital]
  rw [hp,Measure.map_map continuous_conjugationParam.measurable
    (measurable_id.prodMap cayleyTorus_measurePreserving.measurable)]
  rw [← Measure.prod_swap (μ:=cauchyEigenvalueLaw N) (ν:=unHaar N),
    Measure.map_map (continuous_conjugationParam.measurable.comp
      (measurable_id.prodMap cayleyTorus_measurePreserving.measurable)) measurable_swap]
  rfl

theorem matrixCayleyLaw_orbital [NeZero N] :
    Measure.map (matrixCayley (N:=N)) (unHaar N)=
      Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)
        ((cauchyEigenvalueLaw N).prod (unHaar N)) := by
  nth_rewrite 1 [unHaar_eq_cauchy_orbital]
  have hm : Measurable (fun p : (Fin N→ℝ)×UN N=>conjugationParam (p.2,cayleyTorus p.1)) :=
    continuous_conjugationParam.measurable.comp
      (measurable_snd.prodMk (cayleyTorus_measurePreserving.measurable.comp measurable_fst))
  rw [Measure.map_map matrixCayley_measurable hm]
  congr 1
  funext p
  exact matrixCayley_orbital p.1 p.2

private theorem cayleyTorus_conjugate_noPole (x : Fin N→ℝ) (u : UN N) :
    (1+(conjugationParam (u,cayleyTorus x)).val).det≠0 := by
  let z : Fin N→ℂ := fun i=>un1Entry (cayleyTorus x i)
  have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  have he : (conjugationParam (u,cayleyTorus x)).val=u.val*Matrix.diagonal z*u.valᴴ := rfl
  have hd : (1:Matrix (Fin N) (Fin N) ℂ)+Matrix.diagonal z=Matrix.diagonal (fun i=>1+z i) := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_add]
  have hh : 1+u.val*Matrix.diagonal z*u.valᴴ=u.val*Matrix.diagonal (fun i=>1+z i)*u.valᴴ := by
    rw [← hd]
    calc
      _=u.val*1*u.valᴴ+u.val*Matrix.diagonal z*u.valᴴ := by rw [mul_one,hu]
      _=_ := by noncomm_ring
  have hdet : u.val.det*u.valᴴ.det=1 := by rw [← Matrix.det_mul,hu,Matrix.det_one]
  rw [he,hh,Matrix.det_mul,Matrix.det_mul,mul_comm u.val.det,mul_assoc,hdet,mul_one,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>scalarCayleyChart_one_add_ne_zero (x i))

/-- The pole set of the inverse Cayley transform has zero actual
normalized Haar probability in every positive rank. -/
theorem unHaar_ae_cayley_noPole [NeZero N] :
    ∀ᵐ U : UN N ∂unHaar N,(1+U.val).det≠0 := by
  have hm : Measurable (fun U : UN N=>(1+U.val).det) := by fun_prop
  have hf : Measurable (fun p : (Fin N→ℝ)×UN N=>conjugationParam (p.2,cayleyTorus p.1)) :=
    continuous_conjugationParam.measurable.comp
      (measurable_snd.prodMk (cayleyTorus_measurePreserving.measurable.comp measurable_fst))
  have hp : MeasurableSet {U : UN N | (1+U.val).det≠0} :=
    (hm (measurableSet_singleton (0:ℂ))).compl
  rw [unHaar_eq_cauchy_orbital]
  exact (ae_map_iff (p:=fun U : UN N=>(1+U.val).det≠0) hf.aemeasurable hp).2
      (Filter.Eventually.of_forall (fun p=>cayleyTorus_conjugate_noPole p.1 p.2))

def cauchySpectralConstant (N : ℕ) : ℝ :=
  (4:ℝ)^(N*(N-1)/2)/((N.factorial:ℝ)*Real.pi^N)

private theorem cauchySpectralConstant_pos (N : ℕ) : 0<cauchySpectralConstant N := by
  unfold cauchySpectralConstant
  positivity

def cauchySpectralWeight (x : Fin N→ℝ) : ℝ := ∏ i,(1+(x i)^2)⁻¹^N

private theorem cauchySpectralWeight_nonneg (x : Fin N→ℝ) : 0≤cauchySpectralWeight x :=
  Finset.prod_nonneg fun _ _=>by positivity

private theorem cauchySpectralWeight_measurable : Measurable (cauchySpectralWeight (N:=N)) := by
  unfold cauchySpectralWeight
  fun_prop

private theorem cauchyEigenvalueLaw_spectralVolume :
    cauchyEigenvalueLaw N=ENNReal.ofReal (cauchySpectralConstant N) •
      (spectralVolume N).withDensity (fun x=>ENNReal.ofReal (cauchySpectralWeight x)) := by
  have hm : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vandermondeWeight N).measurable
  have hs : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (cauchySpectralWeight x)) :=
    ENNReal.measurable_ofReal.comp cauchySpectralWeight_measurable
  unfold cauchyEigenvalueLaw spectralVolume
  rw [← withDensity_mul _ hm hs,← withDensity_smul _ (hm.mul hs)]
  congr 1
  funext x
  change ENNReal.ofReal (cauchyEigenvalueDensity N x)=
    ENNReal.ofReal (cauchySpectralConstant N)*(ENNReal.ofReal (vandermondeWeight x)*
      ENNReal.ofReal (cauchySpectralWeight x))
  rw [← ENNReal.ofReal_mul (vandermondeWeight_nonneg x),← ENNReal.ofReal_mul (cauchySpectralConstant_pos N).le]
  congr 1
  unfold cauchyEigenvalueDensity cauchySpectralConstant cauchySpectralWeight
  ring

/-- Classical determinant weight on the native complex Hermitian space. -/
def cauchyMatrixWeight (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((1+H*H).det.re)⁻¹^N

theorem cauchyMatrixWeight_measurable : Measurable (cauchyMatrixWeight (N:=N)) := by
  unfold cauchyMatrixWeight
  fun_prop

private theorem cauchyMatrixWeight_orbital (x : Fin N→ℝ) (u : UN N) :
    cauchyMatrixWeight (orbitalDiagonal x u)=cauchySpectralWeight x := by
  have he : 1+orbitalDiagonal (fun i=>(x i)^2) u=orbitalDiagonal (fun i=>1+(x i)^2) u := by
    have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
    unfold orbitalDiagonal
    rw [show realDiagonal (fun i : Fin N=>1+(x i)^2)=1+realDiagonal (fun i=>(x i)^2) by
      ext i j
      by_cases h : i=j
      · subst j; simp [realDiagonal]
      · simp [realDiagonal,h]]
    calc
      _=u.val*1*u.valᴴ+u.val*realDiagonal (fun i=>(x i)^2)*u.valᴴ := by rw [mul_one,hu]
      _=_ := by noncomm_ring
  rw [cauchyMatrixWeight,orbitalDiagonal_sq,he,det_orbitalDiagonal,Complex.ofReal_re]
  unfold cauchySpectralWeight
  rw [← Finset.prod_inv_distrib,Finset.prod_pow]

/-- The exact matrix-variate Cauchy probability density in the native
Hermitian Lebesgue coordinate convention. -/
def cauchyMatrixLaw (N : ℕ) [NeZero N] : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  ENNReal.ofReal (cauchySpectralConstant N/hermitianWeylFactor N) •
    (hermitianVolume N).withDensity (fun H=>ENNReal.ofReal (cauchyMatrixWeight H))

theorem cauchyMatrixLaw_orbital [NeZero N] :
    cauchyMatrixLaw N=Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)
      ((cauchyEigenvalueLaw N).prod (unHaar N)) := by
  let f : (Fin N→ℝ)×UN N→Matrix (Fin N) (Fin N) ℂ := fun p=>orbitalDiagonal p.1 p.2
  let g : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (cauchyMatrixWeight H)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp cauchyMatrixWeight_measurable
  have hs : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (cauchySpectralWeight x)) :=
    ENNReal.measurable_ofReal.comp cauchySpectralWeight_measurable
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  have hp : MeasurePreserving f ((spectralVolume N).prod (unHaar N)) (orbitalVolume N) :=
    ⟨(continuous_orbitalDiagonal N).measurable,rfl⟩
  unfold cauchyMatrixLaw
  rw [hermitianVolume_orbitalVolume,withDensity_smul_measure,smul_smul]
  have hC : ENNReal.ofReal (cauchySpectralConstant N/hermitianWeylFactor N)*
      ENNReal.ofReal (hermitianWeylFactor N)=ENNReal.ofReal (cauchySpectralConstant N) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (cauchySpectralConstant_pos N).le (hermitianWeylFactor_pos N).le),
      div_mul_cancel₀ _ (hermitianWeylFactor_pos N).ne']
  rw [hC,cauchyEigenvalueLaw_spectralVolume,Measure.prod_smul_left,Measure.map_smul _
    (continuous_orbitalDiagonal N).measurable.aemeasurable]
  congr 1
  change (orbitalVolume N).withDensity g=_
  rw [← (measurePreserving_withDensity_pullback hp hg).map_eq,prod_withDensity_left hs]
  have he : g∘f=(fun p : (Fin N→ℝ)×UN N=>ENNReal.ofReal (cauchySpectralWeight p.1)) := by
    funext p
    simp [f,g,cauchyMatrixWeight_orbital]
  rw [he]

/-- Haar U(N) transported by its genuine inverse Cayley chart is exactly
the finite matrix Cauchy ensemble, with the explicit Hermitian density. -/
theorem matrixCayleyLaw_eq_cauchyMatrixLaw [NeZero N] :
    Measure.map (matrixCayley (N:=N)) (unHaar N)=cauchyMatrixLaw N := by
  rw [matrixCayleyLaw_orbital,cauchyMatrixLaw_orbital]


theorem cauchyMatrixLaw_probability [NeZero N] : IsProbabilityMeasure (cauchyMatrixLaw N) := by
  rw [← matrixCayleyLaw_eq_cauchyMatrixLaw]
  refine ⟨?_⟩
  rw [Measure.map_apply matrixCayley_measurable MeasurableSet.univ,preimage_univ,measure_univ]

theorem cauchyMatrixLaw_spectral_law [NeZero N] :
    Measure.map spectralValues (cauchyMatrixLaw N)=Measure.map eigenvalueValues (cauchyEigenvalueLaw N) := by
  rw [cauchyMatrixLaw_orbital,Measure.map_map (continuous_spectralValues N).measurable (continuous_orbitalDiagonal N).measurable]
  have he : spectralValues ∘ (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)=
      eigenvalueValues ∘ Prod.fst := funext fun p=>orbitalDiagonal_spectralValues p.1 p.2
  rw [he,← Measure.map_map (continuous_eigenvalueValues N).measurable measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]


/-- Exact normalizing density constant in Hermitian Lebesgue coordinates
(one real diagonal coordinate and two real off-diagonal coordinates). -/
theorem cauchyMatrixDensity_constant (N : ℕ) :
    cauchySpectralConstant N/hermitianWeylFactor N=
      ((4:ℝ)^(N*(N-1)/2)*(∏ i : Fin N,(i.val.factorial:ℝ)))/Real.pi^(N+N*(N-1)/2) := by
  have hN : (N.factorial:ℝ)≠0 := by positivity
  have hp : (∏ i : Fin N,(i.val.factorial:ℝ))≠0 := by
    exact (Finset.prod_pos fun _ _=>by positivity).ne'
  unfold cauchySpectralConstant hermitianWeylFactor spectralNormalizer
  rw [pow_add]
  field_simp [hN,hp,Real.pi_ne_zero]

theorem matrixCayleyLaw_lebesgue [NeZero N] :
    Measure.map (matrixCayley (N:=N)) (unHaar N)=(hermitianVolume N).withDensity (fun H=>
      ENNReal.ofReal (((4:ℝ)^(N*(N-1)/2)*(∏ i : Fin N,(i.val.factorial:ℝ)))/Real.pi^(N+N*(N-1)/2)*
        cauchyMatrixWeight H)) := by
  have hw : Measurable (fun H : Matrix (Fin N) (Fin N) ℂ=>ENNReal.ofReal (cauchyMatrixWeight H)) :=
    ENNReal.measurable_ofReal.comp cauchyMatrixWeight_measurable
  rw [matrixCayleyLaw_eq_cauchyMatrixLaw,cauchyMatrixLaw,← withDensity_smul _ hw]
  congr 1
  funext H
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul
    (div_nonneg (cauchySpectralConstant_pos N).le (hermitianWeylFactor_pos N).le),cauchyMatrixDensity_constant]

theorem cauchyMatrixLaw_ae_hermitian [NeZero N] :
    ∀ᵐ H ∂cauchyMatrixLaw N,H.IsHermitian := by
  rw [cauchyMatrixLaw_orbital]
  have hf : Measurable (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) :=
    (continuous_orbitalDiagonal N).measurable
  have hm : MeasurableSet {H : Matrix (Fin N) (Fin N) ℂ|H.IsHermitian} := by
    change MeasurableSet {H : Matrix (Fin N) (Fin N) ℂ|Hᴴ=H}
    have hc : Continuous (fun H : Matrix (Fin N) (Fin N) ℂ=>Hᴴ) := by fun_prop
    exact (isClosed_eq hc continuous_id).measurableSet
  exact (ae_map_iff (p:=fun H : Matrix (Fin N) (Fin N) ℂ=>H.IsHermitian) hf.aemeasurable hm).2
    (Filter.Eventually.of_forall fun p=>orbitalDiagonal_hermitian p.1 p.2)

end TruthMines.Core.Probability.GaussianSpectral
