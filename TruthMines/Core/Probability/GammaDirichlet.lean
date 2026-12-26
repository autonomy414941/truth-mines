/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.DirichletSimplex
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! # Gamma–Dirichlet independence

Positive independent Gamma variables of common unit rate are obtained by
multiplying an independent Dirichlet simplex vector and a Gamma variable
whose shape is the sum of the coordinate shapes. This is the native
Lebesgue radial change of variables used in the beta-Hermite model.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real Matrix
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.Probability.DirichletSimplex

private def radialPrefix {n : ℕ} (u : Fin (n+1)→ℝ) : Fin n→ℝ := fun i=>u i.castSucc
private def radius {n : ℕ} (u : Fin (n+1)→ℝ) : ℝ := u (Fin.last n)
private def radial {n : ℕ} (u : Fin (n+1)→ℝ) : Fin (n+1)→ℝ :=
  Fin.snoc (fun i=>radius u*radialPrefix u i) (radius u*(1-∑ i,radialPrefix u i))
private def radialDomain (n : ℕ) : Set (Fin (n+1)→ℝ) :=
  {u | (∀ i,0<radialPrefix u i) ∧ (∑ i,radialPrefix u i)<1 ∧ 0<radius u}
private def posOrthant (n : ℕ) : Set (Fin n→ℝ) := {y | ∀ i,0<y i}

private theorem radial_sum {n : ℕ} (u : Fin (n+1)→ℝ) : ∑ i,radial u i=radius u := by
  rw [Fin.sum_univ_castSucc]
  simp only [radial,Fin.snoc_castSucc,Fin.snoc_last,← Finset.mul_sum]
  ring

private theorem radial_injOn (n : ℕ) : InjOn (radial (n:=n)) (radialDomain n) := by
  intro u hu v hv h
  have hr : radius u=radius v := by rw [← radial_sum u,← radial_sum v,h]
  have hr0 : radius u≠0 := ne_of_gt hu.2.2
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · exact hr
  · have hj:=congrFun h j.castSucc
    simp only [radial,Fin.snoc_castSucc,← hr] at hj
    exact mul_left_cancel₀ hr0 hj

private theorem radial_image (n : ℕ) : radial '' radialDomain n = posOrthant (n+1) := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rw [radial,Fin.snoc_last]
      exact mul_pos hu.2.2 (sub_pos.mpr hu.2.1)
    · rw [radial,Fin.snoc_castSucc]
      exact mul_pos hu.2.2 (hu.1 j)
  · intro hy
    let r := ∑ i,y i
    have hr : 0<r := Finset.sum_pos (fun i _=>hy i) Finset.univ_nonempty
    let u : Fin (n+1)→ℝ := Fin.snoc (fun i=>y i.castSucc/r) r
    have hup (i : Fin n) : radialPrefix u i=y i.castSucc/r := by simp [radialPrefix,u]
    have hur : radius u=r := by simp [radius,u]
    have hsum : (∑ i:Fin n,y i.castSucc)+y (Fin.last n)=r := (Fin.sum_univ_castSucc y).symm
    have hlt : ∑ i,radialPrefix u i<1 := by
      simp_rw [hup]
      rw [← Finset.sum_div,div_lt_iff₀ hr,one_mul]
      linarith [hy (Fin.last n)]
    refine ⟨u,⟨fun i=>by rw [hup];exact div_pos (hy _) hr,hlt,by rw [hur];exact hr⟩,?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [radial,Fin.snoc_last,hur,hup,← Finset.sum_div]
      field_simp
      linarith
    · simp only [radial,Fin.snoc_castSucc,hur,hup]
      field_simp

private def radialDeriv {n : ℕ} (u : Fin (n+1)→ℝ) :
    (Fin (n+1)→ℝ)→L[ℝ](Fin (n+1)→ℝ) :=
  ContinuousLinearMap.pi
    (Fin.snoc (fun i=>radius u • ContinuousLinearMap.proj i.castSucc +
      radialPrefix u i • ContinuousLinearMap.proj (Fin.last n))
      ((1-∑ i,radialPrefix u i) • ContinuousLinearMap.proj (Fin.last n) -
        radius u • ∑ i : Fin n,ContinuousLinearMap.proj i.castSucc))

private theorem hasFDerivAt_radial {n : ℕ} (u : Fin (n+1)→ℝ) :
    HasFDerivAt radial (radialDeriv u) u := by
  apply hasFDerivAt_pi.mpr
  intro k
  refine Fin.lastCases ?_ (fun i=>?_) k
  · simp only [radial,radialDeriv,Fin.snoc_last]
    have hproj (i : Fin n) : HasFDerivAt (fun z : Fin (n+1)→ℝ=>z i.castSucc)
        (ContinuousLinearMap.proj i.castSucc : (Fin (n+1)→ℝ)→L[ℝ]ℝ) u :=
      (ContinuousLinearMap.proj i.castSucc : (Fin (n+1)→ℝ)→L[ℝ]ℝ).hasFDerivAt
    have hsum : HasFDerivAt (fun z : Fin (n+1)→ℝ=>∑ i : Fin n,z i.castSucc)
        (∑ i : Fin n,(ContinuousLinearMap.proj i.castSucc : (Fin (n+1)→ℝ)→L[ℝ]ℝ)) u := by
      exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>hproj i)
    have h1 : HasFDerivAt (fun z : Fin (n+1)→ℝ=>1-∑ i : Fin n,z i.castSucc)
        (-∑ i : Fin n,(ContinuousLinearMap.proj i.castSucc : (Fin (n+1)→ℝ)→L[ℝ]ℝ)) u := by
      convert (hasFDerivAt_const (1:ℝ) u).sub hsum using 1
      simp
    have h := (ContinuousLinearMap.proj (Fin.last n) : (Fin (n+1)→ℝ)→L[ℝ]ℝ).hasFDerivAt.mul h1
    convert h using 1 <;> simp [radialPrefix,radius,sub_eq_add_neg,add_comm,Pi.mul_apply] <;> funext z <;> rfl
  · simp only [radial,radialDeriv,Fin.snoc_castSucc]
    have h := (ContinuousLinearMap.proj (Fin.last n) : (Fin (n+1)→ℝ)→L[ℝ]ℝ).hasFDerivAt
      (x:=u) |>.mul ((ContinuousLinearMap.proj i.castSucc : (Fin (n+1)→ℝ)→L[ℝ]ℝ).hasFDerivAt (x:=u))
    convert h using 1 <;> simp [radialPrefix,radius,add_comm] <;> funext z <;> rfl

private def radialJac {n : ℕ} (u : Fin (n+1)→ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j=>radialDeriv u (Pi.single j 1) i

private theorem radialJac_prefix {n : ℕ} (u : Fin (n+1)→ℝ) (i j : Fin n) :
    radialJac u i.castSucc j.castSucc=if i=j then radius u else 0 := by
  classical
  simp [radialJac,radialDeriv,Pi.single_apply,Fin.castSucc_inj,
    Fin.castSucc_ne_last,eq_comm]

private theorem radialJac_lastColumn {n : ℕ} (u : Fin (n+1)→ℝ) (i : Fin n) :
    radialJac u i.castSucc (Fin.last n)=radialPrefix u i := by
  simp [radialJac,radialDeriv,Pi.single_apply,Fin.castSucc_ne_last]

private theorem radialJac_lastRow {n : ℕ} (u : Fin (n+1)→ℝ) (j : Fin n) :
    radialJac u (Fin.last n) j.castSucc= -radius u := by
  classical
  simp [radialJac,radialDeriv,Pi.single_apply,Fin.castSucc_inj,
    Finset.sum_ite_eq',eq_comm]

private theorem radialJac_corner {n : ℕ} (u : Fin (n+1)→ℝ) :
    radialJac u (Fin.last n) (Fin.last n)=1-∑ i,radialPrefix u i := by
  simp [radialJac,radialDeriv,Pi.single_apply,Fin.castSucc_ne_last]

private theorem radialJac_colsum {n : ℕ} (u : Fin (n+1)→ℝ) (j : Fin (n+1)) :
    ∑ i,radialJac u i j = (Pi.single (Fin.last n) (1:ℝ) : Fin (n+1)→ℝ) j := by
  classical
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp [radialJac_lastColumn,radialJac_corner]
  · simp [radialJac_prefix,radialJac_lastRow,Pi.single_apply,Fin.castSucc_ne_last,
      Finset.sum_ite_eq]

private theorem radialJac_det {n : ℕ} (u : Fin (n+1)→ℝ) :
    (radialJac u).det=(radius u)^n := by
  classical
  let J := radialJac u
  let K := J.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)
  have hK : K.det=J.det := by
    have hrow : (∑ k : Fin (n+1),(1:ℝ) • J k)=Pi.single (Fin.last n) 1 := by
      funext j
      simp only [one_smul]
      change (∑ k : Fin (n+1), (fun l : Fin (n+1)=>J k l)) j=_
      rw [Finset.sum_apply]
      exact radialJac_colsum u j
    have h := Matrix.det_updateRow_sum J (Fin.last n) (fun _=> (1:ℝ))
    rw [hrow] at h
    simpa [K] using h
  rw [← hK,Matrix.det_succ_row K (Fin.last n),Fin.sum_univ_castSucc]
  have hsub : K.submatrix Fin.castSucc Fin.castSucc =
      Matrix.diagonal (fun _ : Fin n=>radius u) := by
    ext i j : 1
    simp [K,J,Matrix.updateRow_ne,Fin.succAbove_last,Fin.castSucc_ne_last,
      radialJac_prefix,Matrix.diagonal_apply]
  simp [K,Pi.single_apply,Fin.castSucc_ne_last,← pow_add,← two_mul]
  change (K.submatrix Fin.castSucc Fin.castSucc).det=_
  rw [hsub,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]


/-- A pointwise positive-support version of the unit-rate Gamma density. -/
def gammaPDFPositive (a x : ℝ) : ℝ≥0∞ :=
  if 0<x then gammaPDF a 1 x else 0

@[fun_prop]
theorem measurable_gammaPDFPositive (a : ℝ) : Measurable (gammaPDFPositive a) := by
  unfold gammaPDFPositive
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a 1)) measurable_const

theorem gammaMeasure_positiveDensity (a : ℝ) :
    gammaMeasure a 1=(volume : Measure ℝ).withDensity (gammaPDFPositive a) := by
  unfold gammaMeasure
  apply withDensity_congr_ae
  have h0 : ∀ᵐ x : ℝ ∂volume,x≠0 := by rw [ae_iff]; simpa using (measure_singleton (0:ℝ))
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [gammaPDFPositive,not_lt.mpr h.le,gammaPDF_of_neg h]
  · simp [gammaPDFPositive,h]

theorem gammaPDFPositive_of_pos (a : ℝ) {x : ℝ} (hx : 0<x) :
    gammaPDFPositive a x=ENNReal.ofReal (x^(a-1)*Real.exp (-x)/Real.Gamma a) := by
  rw [gammaPDFPositive,if_pos hx,gammaPDF_of_nonneg hx.le]
  simp only [Real.one_rpow,one_mul,one_div]
  congr 1
  ring

/-- The normalized Dirichlet density in the independent first n coordinates. -/
def dirichletPDF {n : ℕ} (s : Fin (n+1)→ℝ) (u : Fin n→ℝ) : ℝ≥0∞ :=
  (openDirichletSimplex n).indicator
    (fun v=>ENNReal.ofReal (Real.Gamma (∑ i,s i)/(∏ i,Real.Gamma (s i))) *
      ENNReal.ofReal (dirichletWeight s v)) u

@[fun_prop]
theorem measurable_dirichletPDF {n : ℕ} (s : Fin (n+1)→ℝ) :
    Measurable (dirichletPDF s) :=
  (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_dirichletWeight s))).indicator
    (measurableSet_openDirichletSimplex n)

def dirichletLaw {n : ℕ} (s : Fin (n+1)→ℝ) : Measure (Fin n→ℝ) :=
  volume.withDensity (dirichletPDF s)

theorem dirichletLaw_probability {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    IsProbabilityMeasure (dirichletLaw s) := by
  have hG : 0<Real.Gamma (∑ i,s i) := Real.Gamma_pos_of_pos
    (Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty)
  have hP : 0<∏ i,Real.Gamma (s i) := Finset.prod_pos fun i _=>Real.Gamma_pos_of_pos (hs i)
  constructor
  rw [dirichletLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold dirichletPDF
  have hm : Measurable (fun u=>ENNReal.ofReal (dirichletWeight s u)) :=
    ENNReal.measurable_ofReal.comp (measurable_dirichletWeight s)
  rw [lintegral_indicator (measurableSet_openDirichletSimplex _),
    lintegral_const_mul'' _ hm.aemeasurable,
    dirichletSimplex_lintegral n s hs,← ENNReal.ofReal_mul (div_nonneg hG.le hP.le)]
  rw [show Real.Gamma (∑ i,s i)/(∏ i,Real.Gamma (s i))*
      ((∏ i,Real.Gamma (s i))/Real.Gamma (∑ i,s i))=1 by field_simp [hG.ne',hP.ne'],
    ENNReal.ofReal_one]

theorem gammaProduct_positiveDensity {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    (Measure.pi fun i=>gammaMeasure (s i) 1)=
      (volume : Measure (Fin (n+1)→ℝ)).withDensity (fun x=>∏ i,gammaPDFPositive (s i) (x i)) := by
  let f : Fin (n+1)→ℝ→ℝ≥0∞ := fun i=>gammaPDFPositive (s i)
  have hf (i : Fin (n+1)) : Measurable (f i) := measurable_gammaPDFPositive _
  have hσ (i : Fin (n+1)) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    rw [show (volume : Measure ℝ).withDensity (f i)=gammaMeasure (s i) 1 by
      exact (gammaMeasure_positiveDensity _).symm]
    haveI := isProbabilityMeasure_gammaMeasure (hs i) zero_lt_one
    infer_instance
  simpa only [f,← gammaMeasure_positiveDensity,volume_pi] using
    (@finite_pi_withDensity (Fin (n+1)) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hσ)

/-- Multiply the independent Dirichlet coordinates (with the last
recovered by their unit sum) by a total Gamma radius. -/
def dirichletRadial {n : ℕ} (p : (Fin n→ℝ)×ℝ) : Fin (n+1)→ℝ :=
  Fin.snoc (fun i=>p.2*p.1 i) (p.2*(1-∑ i,p.1 i))

@[fun_prop]
theorem measurable_dirichletRadial (n : ℕ) : Measurable (dirichletRadial (n:=n)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [dirichletRadial,Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

private theorem measurableSet_radialDomain (n : ℕ) : MeasurableSet (radialDomain n) := by
  rw [show radialDomain n=({u : Fin (n+1)→ℝ | radialPrefix u∈openDirichletSimplex n} ∩
    {u | 0<radius u}) by ext u; simp [radialDomain,openDirichletSimplex,and_assoc]]
  exact (measurableSet_openDirichletSimplex n).preimage (by unfold radialPrefix;fun_prop) |>.inter
    (measurableSet_lt measurable_const (by unfold radius;fun_prop))

private theorem measurableSet_posOrthant (n : ℕ) : MeasurableSet (posOrthant n) := by
  rw [show posOrthant n=⋂ i:Fin n,{x | 0<x i} by ext x; simp [posOrthant]]
  exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem radial_split (n : ℕ) (z : Fin (n+1)→ℝ) :
    simplexSplit n z=(radialPrefix z,radius z) := by
  apply Prod.ext
  · ext i
    simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm,radialPrefix]
    rfl
  · simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm,radius]

private theorem radialDeriv_det {n : ℕ} (u : Fin (n+1)→ℝ) :
    (radialDeriv u).det=(radius u)^n := by
  rw [← radialJac_det u]
  change LinearMap.det (radialDeriv u).toLinearMap=_
  rw [← LinearMap.det_toMatrix']
  congr 1

private theorem radial_density {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i)
    (u : Fin (n+1)→ℝ) (hu : u∈radialDomain n) :
    ENNReal.ofReal ((radius u)^n)*(∏ i,gammaPDFPositive (s i) (radial u i))=
      dirichletPDF s (radialPrefix u)*gammaPDFPositive (∑ i,s i) (radius u) := by
  classical
  let r := radius u
  let w : Fin (n+1)→ℝ := Fin.snoc (radialPrefix u) (1-∑ i,radialPrefix u i)
  let S := ∑ i,s i
  let G := ∏ i,Real.Gamma (s i)
  have hr : 0<r := hu.2.2
  have hw (i : Fin (n+1)) : 0<w i := by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [w] using sub_pos.mpr hu.2.1
    · simpa [w] using hu.1 j
  have hsumw : ∑ i,w i=1 := by rw [Fin.sum_univ_castSucc];simp [w]
  have hrad (i : Fin (n+1)) : radial u i=r*w i := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [radial,w,r]
  have hS : 0<S := Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty
  have hΓ : 0<Real.Gamma S := Real.Gamma_pos_of_pos hS
  have hG : 0<G := Finset.prod_pos fun i _=>Real.Gamma_pos_of_pos (hs i)
  have hweight : dirichletWeight s (radialPrefix u)=∏ i,w i^(s i-1) := by
    rw [Fin.prod_univ_castSucc]
    simp [dirichletWeight,w]
  have hweightnon : 0≤dirichletWeight s (radialPrefix u) := by rw [hweight]; exact Finset.prod_nonneg fun i _=>Real.rpow_nonneg (hw i).le _
  simp_rw [hrad,gammaPDFPositive_of_pos _ (mul_pos hr (hw _))]
  rw [dirichletPDF,Set.indicator_of_mem (show radialPrefix u∈openDirichletSimplex n from ⟨hu.1,hu.2.1⟩),
    gammaPDFPositive_of_pos _ hr,← ENNReal.ofReal_prod_of_nonneg (fun i _=>
      div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hr.le (hw i).le) _) (Real.exp_nonneg _))
        (Real.Gamma_pos_of_pos (hs i)).le),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ← ENNReal.ofReal_mul (div_nonneg hΓ.le hG.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hΓ.le hG.le) hweightnon)]
  congr 1
  change r^n*(∏ i,(r*w i)^(s i-1)*Real.exp (-(r*w i))/Real.Gamma (s i))=
    Real.Gamma S/G*dirichletWeight s (radialPrefix u)*(r^(S-1)*Real.exp (-r)/Real.Gamma S)
  have hpow : ∑ i:Fin (n+1),(s i-1)=S-(n+1:ℕ) := by
    simp [S,Finset.sum_sub_distrib]
  have hprod : (∏ i,(r*w i)^(s i-1)*Real.exp (-(r*w i))/Real.Gamma (s i))=
      r^(S-(n+1:ℕ))*(∏ i,w i^(s i-1))*Real.exp (-r)/G := by
    simp_rw [Real.mul_rpow hr.le (hw _).le,Finset.prod_div_distrib,Finset.prod_mul_distrib]
    rw [← Real.rpow_sum_of_pos hr,hpow,← Real.exp_sum]
    have he : ∑ i:Fin (n+1),-(r*w i) = -r := by rw [Finset.sum_neg_distrib,← Finset.mul_sum,hsumw,mul_one]
    rw [he]
  rw [hprod,hweight,← Real.rpow_natCast r n]
  have hpow' : r^(n:ℝ)*r^(S-(n+1:ℕ))=r^(S-1) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [show r^(n:ℝ)*(r^(S-(n+1:ℕ))*(∏ i,w i^(s i-1))*Real.exp (-r)/G)=
       (r^(n:ℝ)*r^(S-(n+1:ℕ)))*(∏ i,w i^(s i-1))*Real.exp (-r)/G by ring,hpow']
  field_simp [hΓ.ne',hG.ne']
  <;> ring

/-- The independent unit-rate Gamma vector equals an independent
Dirichlet direction times a Gamma radius of the total shape. -/
theorem gammaDirichlet_radialLaw {n : ℕ} (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    Measure.map dirichletRadial ((dirichletLaw s).prod (gammaMeasure (∑ i,s i) 1))=
      Measure.pi (fun i=>gammaMeasure (s i) 1) := by
  classical
  let S := ∑ i,s i
  let d := dirichletPDF s
  let g := gammaPDFPositive S
  let G : (Fin (n+1)→ℝ)→ℝ≥0∞ := fun x=>∏ i,gammaPDFPositive (s i) (x i)
  have hd : Measurable d := measurable_dirichletPDF s
  have hg : Measurable g := measurable_gammaPDFPositive S
  have hG : Measurable G := measurable_prod _ (fun i _=>(measurable_gammaPDFPositive _).comp (measurable_pi_apply i))
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_dirichletRadial n),gammaProduct_positiveDensity s hs]
  change (∫⁻ p,f (dirichletRadial p) ∂((volume.withDensity d).prod (gammaMeasure S 1)))=
    ∫⁻ x,f x ∂(volume.withDensity G)
  have hfm : Measurable (fun p : (Fin n→ℝ)×ℝ=>f (dirichletRadial p)) :=
    hf.comp (measurable_dirichletRadial n)
  rw [gammaMeasure_positiveDensity S,prod_withDensity hd hg,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfm,
    lintegral_withDensity_eq_lintegral_mul _ hG hf]
  change (∫⁻ p : (Fin n→ℝ)×ℝ,d p.1*g p.2*f (dirichletRadial p) ∂volume)=
      ∫⁻ x,G x*f x
  rw [← (simplexSplit_preserving n).lintegral_comp (by fun_prop :
    Measurable (fun p : (Fin n→ℝ)×ℝ=>d p.1*g p.2*f (dirichletRadial p)))]
  simp_rw [radial_split]
  change (∫⁻ u,d (radialPrefix u)*g (radius u)*f (radial u))=∫⁻ x,G x*f x
  have hD := measurableSet_radialDomain n
  have hO := measurableSet_posOrthant (n+1)
  have hleft : (∫⁻ u,d (radialPrefix u)*g (radius u)*f (radial u))=
      ∫⁻ u in radialDomain n,d (radialPrefix u)*g (radius u)*f (radial u) := by
    rw [← lintegral_indicator hD]
    apply lintegral_congr
    intro u
    by_cases hu : u∈radialDomain n
    · simp [hu]
    · rw [Set.indicator_of_notMem hu]
      by_cases hp : radialPrefix u∈openDirichletSimplex n
      · have hr : ¬0<radius u := by intro h; exact hu ⟨hp.1,hp.2,h⟩
        simp [g,gammaPDFPositive,hr]
      · simp [d,dirichletPDF,hp]
  have hright : (∫⁻ x,G x*f x)=∫⁻ x in posOrthant (n+1),G x*f x := by
    rw [← lintegral_indicator hO]
    apply lintegral_congr
    intro x
    by_cases hx : x∈posOrthant (n+1)
    · simp [hx]
    · obtain ⟨i,hi⟩ : ∃ i,¬0<x i := by simpa [posOrthant,not_forall] using hx
      have hz : G x=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gammaPDFPositive,hi])
      simp [hx,hz]
  rw [hleft,hright]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Fin (n+1)→ℝ)) hD
      (fun u _=>(hasFDerivAt_radial u).hasFDerivWithinAt) (radial_injOn n) (fun x=>G x*f x)
  rw [radial_image n] at hchange
  rw [hchange]
  apply setLIntegral_congr_fun hD
  intro u hu
  change d (radialPrefix u)*g (radius u)*f (radial u)=
    ENNReal.ofReal |(radialDeriv u).det| * (G (radial u)*f (radial u))
  rw [radialDeriv_det,abs_of_nonneg (pow_nonneg hu.2.2.le _),← mul_assoc]
  change dirichletPDF s (radialPrefix u)*gammaPDFPositive (∑ i,s i) (radius u)*f (radial u)=
    (ENNReal.ofReal ((radius u)^n)*(∏ i,gammaPDFPositive (s i) (radial u i)))*f (radial u)
  rw [radial_density s hs u hu]

end TruthMines.Core.Probability.DirichletSimplex
