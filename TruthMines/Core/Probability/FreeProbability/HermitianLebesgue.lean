/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEOrbitalLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Hermitian entry coordinates, Lebesgue volume, and the actual Gaussian density -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
/-- The independent strict upper-triangle labels of a Hermitian matrix. -/
abbrev HermitianUpper (N : ℕ) := {p : Fin N×Fin N // p.1 < p.2}

private def pairTriangleEquiv (N : ℕ) : (Fin N×Fin N) ≃ Fin N ⊕ (HermitianUpper N×Bool) where
  toFun p := if h:p.1 < p.2 then Sum.inr (⟨p,h⟩,false)
    else if h':p.2 < p.1 then Sum.inr (⟨(p.2,p.1),h'⟩,true) else Sum.inl p.1
  invFun := Sum.elim (fun i=>(i,i)) (fun q=>if q.2 then (q.1.val.2,q.1.val.1) else q.1.val)
  left_inv := by
    rintro ⟨i,j⟩
    dsimp
    by_cases h : i < j
    · simp [h]
    · by_cases h' : j < i
      · simp [h,h']
      · have he : i=j := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        subst j
        simp
  right_inv := by
    intro q
    cases q with
    | inl i => simp
    | inr q =>
      obtain ⟨⟨⟨i,j⟩,h⟩,b⟩ := q
      cases b <;> simp [h,not_lt_of_gt h]

private theorem sum_triangle {N : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin N→Fin N→R) :
    (∑ i,∑ j,f i j)=(∑ i,f i i)+∑ p : HermitianUpper N,(f p.val.1 p.val.2+f p.val.2 p.val.1) := by
  let e := pairTriangleEquiv N
  calc
    _ = ∑ p : Fin N×Fin N,f p.1 p.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ q : Fin N ⊕ (HermitianUpper N×Bool),f (e.symm q).1 (e.symm q).2 :=
      Fintype.sum_equiv e _ _ (fun p=>by simp)
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      congr 1
      apply sum_congr rfl
      intro p _
      simp [e,pairTriangleEquiv,Fintype.sum_bool,add_comm]

private theorem card_upper (N : ℕ) : Fintype.card (HermitianUpper N)=N*(N-1)/2 := by
  have h := Fintype.card_congr (pairTriangleEquiv N)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_bool] at h
  rw [Nat.mul_sub,Nat.mul_one]
  omega

abbrev HermitianCoords (N : ℕ) := (Fin N→ℝ)×(HermitianUpper N→ℂ)

def hermitianFromCoords (N : ℕ) (p : HermitianCoords N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=> if h:i=j then (p.1 i:ℂ) else if h':i < j then p.2 ⟨(i,j),h'⟩
    else star (p.2 ⟨(j,i),lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩)

@[simp] theorem hermitianFromCoords_diag (N : ℕ) (p : HermitianCoords N) (i : Fin N) :
    hermitianFromCoords N p i i=(p.1 i:ℂ) := by simp [hermitianFromCoords]

theorem hermitianFromCoords_upper (N : ℕ) (p : HermitianCoords N) (i j : Fin N) (h : i < j) :
    hermitianFromCoords N p i j=p.2 ⟨(i,j),h⟩ := by simp [hermitianFromCoords,h,ne_of_lt h]

theorem hermitianFromCoords_lower (N : ℕ) (p : HermitianCoords N) (i j : Fin N) (h : j < i) :
    hermitianFromCoords N p i j=star (p.2 ⟨(j,i),h⟩) := by simp [hermitianFromCoords,not_lt_of_gt h,ne_of_gt h]

theorem hermitianFromCoords_hermitian (N : ℕ) (p : HermitianCoords N) : (hermitianFromCoords N p).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [hermitianFromCoords_lower N p j i h,hermitianFromCoords_upper N p i j h,star_star]
  · simp
  · rw [hermitianFromCoords_upper N p j i h,hermitianFromCoords_lower N p i j h]

theorem continuous_hermitianFromCoords (N : ℕ) : Continuous (hermitianFromCoords N) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  rcases lt_trichotomy i j with h|rfl|h
  · simp_rw [hermitianFromCoords_upper N _ i j h]; fun_prop
  · simp_rw [hermitianFromCoords_diag]; fun_prop
  · simp_rw [hermitianFromCoords_lower N _ i j h]; fun_prop

theorem hermitian_diag_im {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) (i : Fin N) :
    (B i i).im=0 := by
  have he := congrArg Complex.im (hB.apply i i)
  simp [Complex.star_def] at he
  linarith

theorem trace_hermitianCoords {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian)
    (p : HermitianCoords N) :
    (B*hermitianFromCoords N p).trace.re=
      (∑ i,(B i i).re*p.1 i)+∑ q : HermitianUpper N,((2:ℂ)*B q.val.2 q.val.1*p.2 q).re := by
  change (∑ i : Fin N,∑ j : Fin N,B i j*hermitianFromCoords N p j i).re=_
  simp only [Complex.re_sum]
  rw [sum_triangle]
  congr 1
  · simp [Complex.mul_re]
  · apply sum_congr rfl
    intro q _
    obtain ⟨⟨i,j⟩,h⟩ := q
    rw [hermitianFromCoords_lower N p j i h,hermitianFromCoords_upper N p i j h,← hB.apply i j]
    simp [Complex.mul_re,Complex.mul_im,Complex.star_def]
    ring

theorem trace_sq_hermitianCoords {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) :
    (B*B).trace=(∑ i,((B i i).re:ℂ)^2)+∑ q : HermitianUpper N,(2:ℂ)*(Complex.normSq (B q.val.2 q.val.1):ℂ) := by
  rw [trace_sq_hermitian B hB,sum_triangle]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Complex.normSq_apply,hermitian_diag_im B hB i]
    push_cast
    ring
  · apply sum_congr rfl
    intro q _
    rw [← hB.apply q.val.1 q.val.2,Complex.star_def,Complex.normSq_conj]
    ring

def hermitianCoordGaussian (N : ℕ) : Measure (HermitianCoords N) :=
  (Measure.pi (fun _ : Fin N=>gaussianReal 0 1)).prod (Measure.pi (fun _ : HermitianUpper N=>cGaussian 1))

local instance : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one

theorem hermitianCoordGaussian_probability (N : ℕ) : IsProbabilityMeasure (hermitianCoordGaussian N) := by
  unfold hermitianCoordGaussian; infer_instance

theorem hermitianCoordGaussian_character {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) :
    (∫ p,Complex.exp (((B*hermitianFromCoords N p).trace.re:ℂ)*I) ∂hermitianCoordGaussian N)=
      Complex.exp (-(B*B).trace/2) := by
  rw [hermitianCoordGaussian]
  simp_rw [trace_hermitianCoords B hB,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun p : Fin N→ℝ=>Complex.exp (((∑ i,(B i i).re*p i):ℝ)*I))
    (fun p : HermitianUpper N→ℂ=>Complex.exp (((∑ q : HermitianUpper N,((2:ℂ)*B q.val.2 q.val.1*p q).re):ℝ)*I))]
  have h1 : (∫ p : Fin N→ℝ,Complex.exp (((∑ i,(B i i).re*p i):ℝ)*I)
      ∂Measure.pi (fun _ : Fin N=>gaussianReal 0 1))=
    ∏ i : Fin N,Complex.exp (-((B i i).re:ℂ)^2/2) := by
    push_cast
    simp_rw [sum_mul,Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i : Fin N=>fun t : ℝ=>Complex.exp (((B i i).re:ℂ)*(t:ℂ)*I))]
    apply prod_congr rfl; intro i _
    simpa [Complex.ofReal_mul] using realGaussian_character 1 (B i i).re
  have h2 : (∫ p : HermitianUpper N→ℂ,Complex.exp (((∑ q : HermitianUpper N,((2:ℂ)*B q.val.2 q.val.1*p q).re):ℝ)*I)
      ∂Measure.pi (fun _ : HermitianUpper N=>cGaussian 1))=
    ∏ q : HermitianUpper N,Complex.exp (-(Complex.normSq (B q.val.2 q.val.1):ℂ)) := by
    push_cast
    simp_rw [sum_mul,Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun q : HermitianUpper N=>fun t : ℂ=>Complex.exp ((((2:ℂ)*B q.val.2 q.val.1*t).re:ℂ)*I))]
    apply prod_congr rfl; intro q _
    rw [complexStandardGaussian_character,Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
    ring
  rw [h1,h2,← Complex.exp_sum,← Complex.exp_sum,← Complex.exp_add,trace_sq_hermitianCoords B hB]
  congr 1
  have hd : (∑ i : Fin N,-((B i i).re:ℂ)^2/2)=-(∑ i : Fin N,((B i i).re:ℂ)^2)/2 := by rw [← Finset.sum_div,Finset.sum_neg_distrib]
  rw [hd,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring

/-- Hermitian Lebesgue volume pushed forward from independent real
diagonal and complex strict upper entries. This is supported on the
Hermitian subspace and is not ambient complex-matrix Lebesgue measure. -/
def hermitianVolume (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (hermitianFromCoords N) volume

theorem standardGUELaw_coords (N : ℕ) :
    standardGUELaw N=Measure.map (hermitianFromCoords N) (hermitianCoordGaussian N) := by
  haveI := standardGUELaw_probability N
  haveI := hermitianCoordGaussian_probability N
  apply matrixLaw_ext_character N
  intro A
  rw [standardGUELaw_character,integral_map (continuous_hermitianFromCoords N).measurable.aemeasurable (by fun_prop)]
  have he (p : HermitianCoords N) :
      (A*hermitianFromCoords N p).trace.re=(hermitianPart A*hermitianFromCoords N p).trace.re :=
    (trace_re_hermitianPart A _ (hermitianFromCoords_hermitian N p)).symm
  simp_rw [he]
  exact (hermitianCoordGaussian_character _ (hermitianPart_isHermitian A)).symm

def hermitianGaussianDensity (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((Real.sqrt (2*Real.pi))⁻¹)^N*(Real.pi⁻¹)^(N*(N-1)/2)*Real.exp (-(H*H).trace.re/2)

theorem hermitianGaussianDensity_pos (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    0<hermitianGaussianDensity N H := by unfold hermitianGaussianDensity; positivity

theorem continuous_hermitianGaussianDensity (N : ℕ) : Continuous (hermitianGaussianDensity N) := by
  unfold hermitianGaussianDensity
  fun_prop

theorem trace_hermitianCoord_square (N : ℕ) (p : HermitianCoords N) :
    (hermitianFromCoords N p*hermitianFromCoords N p).trace.re=
      (∑ i,(p.1 i)^2)+∑ q : HermitianUpper N,2*‖p.2 q‖^2 := by
  rw [trace_sq_hermitianCoords _ (hermitianFromCoords_hermitian N p),Complex.add_re,Complex.re_sum,Complex.re_sum]
  simp only [hermitianFromCoords_diag,Complex.ofReal_re,← Complex.ofReal_pow]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [hermitianFromCoords_lower N p _ _ q.property,Complex.star_def,Complex.normSq_conj,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num
  rw [Complex.sq_norm]

theorem upperGaussian_volume (N : ℕ) :
    Measure.pi (fun _ : HermitianUpper N=>cGaussian 1)=(volume : Measure (HermitianUpper N→ℂ)).withDensity
      (fun z=>∏ q : HermitianUpper N,ENNReal.ofReal (gaussianDensity 1 (z q))) := by
  let f : HermitianUpper N→ℂ→ℝ≥0∞ := fun _ z=>ENNReal.ofReal (gaussianDensity 1 z)
  have hf (i : HermitianUpper N) : Measurable (f i) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianDensity 1).measurable
  have hs (i : HermitianUpper N) : SigmaFinite ((volume : Measure ℂ).withDensity (f i)) := by
    change SigmaFinite (cGaussian 1); infer_instance
  simpa only [f,cGaussian,volume_pi] using
    (@finite_pi_withDensity (HermitianUpper N) ℂ inferInstance inferInstance (volume : Measure ℂ) inferInstance f hf hs)

theorem hermitianCoordGaussian_volume (N : ℕ) :
    hermitianCoordGaussian N=(volume : Measure (HermitianCoords N)).withDensity
      (fun p=>ENNReal.ofReal (hermitianGaussianDensity N (hermitianFromCoords N p))) := by
  have h1 : Measurable (fun z : Fin N→ℝ=>∏ i : Fin N,gaussianPDF 0 1 (z i)) :=
    measurable_prod _ (fun i _=>(measurable_gaussianPDF 0 1).comp (measurable_pi_apply i))
  have h2 : Measurable (fun z : HermitianUpper N→ℂ=>∏ i : HermitianUpper N,ENNReal.ofReal (gaussianDensity 1 (z i))) :=
    measurable_prod _ (fun i _=>(ENNReal.measurable_ofReal.comp (continuous_gaussianDensity 1).measurable).comp (measurable_pi_apply i))
  rw [hermitianCoordGaussian,show Measure.pi (fun _ : Fin N=>gaussianReal 0 1) = standardSpectralBase N by rfl,
    standardSpectralBase_lebesgue,upperGaussian_volume,prod_withDensity h1 h2]
  congr 1
  funext p
  change (∏ i : Fin N,ENNReal.ofReal (gaussianPDFReal 0 1 (p.1 i)))*
    (∏ q : HermitianUpper N,ENNReal.ofReal (gaussianDensity 1 (p.2 q)))=_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>gaussianPDFReal_nonneg 0 1 (p.1 i)),
    ← ENNReal.ofReal_prod_of_nonneg (fun q _=>gaussianDensity_nonneg zero_lt_one (p.2 q)),
    ← ENNReal.ofReal_mul (prod_nonneg fun i _=>gaussianPDFReal_nonneg 0 1 (p.1 i))]
  congr 1
  rw [hermitianGaussianDensity,trace_hermitianCoord_square]
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,gaussianDensity,
    mul_one,div_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,card_upper,← Real.exp_sum]
  calc
    _ = (Real.sqrt (2*Real.pi))⁻¹^N*Real.pi⁻¹^(N*(N-1)/2)*
      (Real.exp (∑ i : Fin N,-(p.1 i)^2/2)*Real.exp (∑ q : HermitianUpper N,-‖p.2 q‖^2)) := by ring
    _ = _ := by
      rw [← Real.exp_add,← Finset.sum_div,Finset.sum_neg_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
      congr 2
      ring

/-- The actual unscaled Hermitian Gaussian matrix has its ordinary
density in the independent-entry Lebesgue coordinates. -/
theorem standardGUELaw_volume (N : ℕ) :
    standardGUELaw N=(hermitianVolume N).withDensity (fun H=>ENNReal.ofReal (hermitianGaussianDensity N H)) := by
  rw [standardGUELaw_coords,hermitianCoordGaussian_volume]
  have h : MeasurePreserving (hermitianFromCoords N) volume (hermitianVolume N) :=
    ⟨(continuous_hermitianFromCoords N).measurable,rfl⟩
  exact (measurePreserving_withDensity_pullback h
    (ENNReal.measurable_ofReal.comp (continuous_hermitianGaussianDensity N).measurable)).map_eq
def hermitianToCoords (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : HermitianCoords N :=
  (fun i=>(H i i).re,fun q=>H q.val.1 q.val.2)

theorem hermitianCoords_left_inv (N : ℕ) (p : HermitianCoords N) :
    hermitianToCoords N (hermitianFromCoords N p)=p := by
  apply Prod.ext
  · funext i; simp [hermitianToCoords]
  · funext q; exact hermitianFromCoords_upper N p _ _ q.property

theorem hermitianCoords_right_inv (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    hermitianFromCoords N (hermitianToCoords N H)=H := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · rw [hermitianFromCoords_upper N _ i j h]; rfl
  · rw [hermitianFromCoords_diag]; change (((H i i).re:ℝ):ℂ)=H i i
    exact Complex.ext (by simp) (by simp [hermitian_diag_im H hH i])
  · rw [hermitianFromCoords_lower N _ i j h]; exact hH.apply i j
theorem hermitianVolume_ae_hermitian (N : ℕ) : ∀ᵐ H ∂hermitianVolume N,H.IsHermitian := by
  have hHerm : IsClosed {H : Matrix (Fin N) (Fin N) ℂ | H.IsHermitian} := by
    change IsClosed {H : Matrix (Fin N) (Fin N) ℂ | Hᴴ=H}
    exact isClosed_eq (by fun_prop) continuous_id
  have hs : MeasurableSet {H : Matrix (Fin N) (Fin N) ℂ | ¬H.IsHermitian} := hHerm.measurableSet.compl
  rw [ae_iff,hermitianVolume,Measure.map_apply (continuous_hermitianFromCoords N).measurable hs]
  have h : (hermitianFromCoords N)⁻¹' {H | ¬H.IsHermitian}=∅ := by
    ext p; simp [hermitianFromCoords_hermitian N p]
  rw [h,measure_empty]

theorem hermitianVolume_inverseDensity (N : ℕ) :
    hermitianVolume N=(standardGUELaw N).withDensity (fun H=>(ENNReal.ofReal (hermitianGaussianDensity N H))⁻¹) := by
  let dH : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (hermitianGaussianDensity N H)
  have hH : Measurable dH := ENNReal.measurable_ofReal.comp (continuous_hermitianGaussianDensity N).measurable
  have hInv : Measurable (fun H=>(dH H)⁻¹) := hH.inv
  rw [standardGUELaw_volume]
  change hermitianVolume N=((hermitianVolume N).withDensity dH).withDensity (fun H=>(dH H)⁻¹)
  rw [← withDensity_mul _ hH hInv]
  have he : dH*(fun H=>(dH H)⁻¹)=(fun _=>1) := funext (fun H=>ENNReal.mul_inv_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (hermitianGaussianDensity_pos N H)) ENNReal.ofReal_ne_top)
  rw [he,withDensity_const,one_smul]

theorem hermitianVolume_sigmaFinite (N : ℕ) : SigmaFinite (hermitianVolume N) := by
  haveI := standardGUELaw_probability N
  rw [hermitianVolume_inverseDensity]
  exact SigmaFinite.withDensity_of_ne_top' (fun H=>ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (hermitianGaussianDensity_pos N H)))

/-- Determinant of diagonal congruence in independent real Hermitian coordinates.
The strict-upper complex coordinate contributes its squared real scale. -/
theorem hermitianDiagonalScalingProduct {N : ℕ} (d : Fin N → ℝ) :
    (∏ i, d i^2) * (∏ q : HermitianUpper N, (d q.val.1*d q.val.2)^2) =
      (∏ i, d i)^(2*N) := by
  let e := pairTriangleEquiv N
  have h' : (∏ i : Fin N,∏ j : Fin N,d i*d j)=
      (∏ i,d i^2) * (∏ q : HermitianUpper N,(d q.val.1*d q.val.2)^2) := by
    calc
      _ = ∏ p : Fin N×Fin N,d p.1*d p.2 := (Fintype.prod_prod_type _).symm
      _ = ∏ q : Fin N ⊕ (HermitianUpper N×Bool),d (e.symm q).1*d (e.symm q).2 :=
        Fintype.prod_equiv e _ _ (fun p=>by simp)
      _ = _ := by
        rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
        congr 1
        · simp [e,pairTriangleEquiv,pow_two]
        · apply Finset.prod_congr rfl
          intro q _
          simp [e,pairTriangleEquiv,pow_two,mul_comm,mul_left_comm,mul_assoc]
  have hf : (∏ i : Fin N,∏ j : Fin N,d i*d j)=(∏ i,d i)^(2*N) := by
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [Finset.prod_pow,← pow_add]
    congr 1
    omega
  exact h'.symm.trans hf

end TruthMines.Core.Probability.GaussianSpectral
