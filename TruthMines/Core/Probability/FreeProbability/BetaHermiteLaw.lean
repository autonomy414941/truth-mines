/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaHermiteMatrix
public import TruthMines.Core.Probability.FreeProbability.BetaHermiteDensity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The beta-Hermite spectral law

A genuine positive Jacobi border can be read in the independent Gamma
arrow coordinates and then in the new endpoint residue coordinates.
The two native Jacobians give the exact all-beta spectral law by
induction, with no assumed matrix eigenvalue density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real Matrix Polynomial
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
namespace TruthMines.Core.Probability.GaussianSpectral

def arrowSignature {n : ℕ} (x : Fin (n+1)→ℝ) (a : Fin (n+2)→ℝ) :
    (Fin (n+3)→ℝ)×(Fin (n+2)→ℝ) :=
  (polynomialValues (n+2) (arrowPolynomial x (fun i=>a i.castSucc) (a (Fin.last (n+1)))),
    polynomialValues (n+1) (dixonRootPoly x))

@[fun_prop]
theorem continuous_arrowSignature (n : ℕ) :
    Continuous (fun p : (Fin (n+1)→ℝ)×(Fin (n+2)→ℝ)=>arrowSignature p.1 p.2) := by
  unfold arrowSignature
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · simp only [polynomialValues,arrowPolynomial,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,dixonMixturePoly,Polynomial.eval_finsetSum,
      dixonNodePoly,dixonRootPoly_eval]
    fun_prop
  · simp only [polynomialValues,dixonRootPoly_eval]
    fun_prop

theorem arrowSignature_coordinates {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    arrowSignature x (arrowCoordinates x y)=spectrumSignature (y,dixonMap y x) := by
  have hy' := strictMono_arrowChamber hy
  have hw : fullDirichletCoordinates (dixonMap y x)=dixonWeights y x := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · have h := dixonWeights_sum hy' x
      rw [Fin.sum_univ_castSucc] at h
      simp only [fullDirichletCoordinates,Fin.snoc_last,dixonMap]
      linarith
    · simp [fullDirichletCoordinates,dixonMap]
  simp only [arrowSignature,arrowCoordinates,Fin.snoc_castSucc,Fin.snoc_last,
    arrowPolynomial_coordinates hx,spectrumSignature,hw]
  rw [← dixonRootPoly_eq_mixture hy' x]

private theorem measurable_dixonMap_joint (n : ℕ) :
    Measurable (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>dixonMap p.1 p.2) := by
  unfold dixonMap dixonWeights
  fun_prop

private def hermiteJointDomain (n : ℕ) : Set ((Fin (n+1)→ℝ)×(Fin (n+2)→ℝ)) :=
  {p | p.2∈arrowChamber p.1}

private theorem measurableSet_hermiteJointDomain (n : ℕ) :
    MeasurableSet (hermiteJointDomain n) := by
  rw [show hermiteJointDomain n=⋂ i : Fin (n+1),
      {p | p.2 i.castSucc<p.1 i}∩{p | p.1 i<p.2 i.succ} by
    ext p; simp [hermiteJointDomain,arrowChamber,dixonInterlacing]]
  exact MeasurableSet.iInter fun i=>
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

private def hermiteJointIntegrand {n : ℕ} (α : ℝ)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞)
    (p : (Fin (n+1)→ℝ)×(Fin (n+2)→ℝ)) : ℝ≥0∞ :=
  (hermiteJointDomain n).indicator (fun q=>
    ENNReal.ofReal (dixonVandermonde q.2*Real.exp (-hermiteEnergy q.2/2)*
      dixonAndersonWeight q.2 (fun _=>α) q.1/
      (hermiteOrderedZ α (n+1)*Real.sqrt (2*Real.pi)*(Real.Gamma α)^(n+1)))*
      f (spectrumSignature (q.2,dixonMap q.2 q.1))) p

private theorem measurable_hermiteJointIntegrand {n : ℕ} (α : ℝ)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞) (hf : Measurable f) :
    Measurable (hermiteJointIntegrand α f) := by
  unfold hermiteJointIntegrand
  apply Measurable.indicator _ (measurableSet_hermiteJointDomain n)
  apply Measurable.mul
  · unfold hermiteEnergy dixonAndersonWeight dixonVandermonde
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  · exact hf.comp ((continuous_spectrumSignature (n+1)).measurable.comp
      (measurable_snd.prodMk ((measurable_dixonMap_joint n).comp measurable_swap)))

private theorem hermiteArrow_inner {n : ℕ} (α : ℝ) (hα : 0<α)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞) (hf : Measurable f)
    (x : Fin (n+1)→ℝ) :
    (∫⁻ y,hermiteJointIntegrand α f (x,y))=
      orderedHermitePDF α x*(∫⁻ a,arrowEntryPDF α a*f (arrowSignature x a)) := by
  classical
  by_cases hx : StrictMono x
  · let F : (Fin (n+2)→ℝ)→ℝ≥0∞ := fun a=>arrowEntryPDF α a*f (arrowSignature x a)
    have hF : Measurable F :=
      (measurable_arrowEntryPDF α n).mul
        (hf.comp ((continuous_arrowSignature n).measurable.comp (measurable_const.prodMk measurable_id)))
    have hpos : (∫⁻ a,F a)=∫⁻ a in positiveArrowEntries n,F a := by
      rw [← lintegral_indicator (measurableSet_positiveArrowEntries n)]
      apply lintegral_congr
      intro a
      by_cases ha : a∈positiveArrowEntries n
      · simp [ha]
      · obtain ⟨i,hi⟩ : ∃ i : Fin (n+1),¬0<a i.castSucc := by simpa [positiveArrowEntries,not_forall] using ha
        have h0 : arrowEntryPDF α a=0 := by
          unfold arrowEntryPDF
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gammaPDFPositive,hi]),zero_mul]
        simp [ha,F,h0]
    have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure (Fin (n+2)→ℝ)) (measurableSet_arrowChamber x)
        (fun y _=>(hasFDerivAt_arrowCoordinates x y).hasFDerivWithinAt)
        (arrowCoordinates_injOn hx) F
    rw [arrowCoordinates_image hx] at hchange
    change _=orderedHermitePDF α x*(∫⁻ a,F a)
    rw [hpos,hchange]
    have hfin : orderedHermitePDF α x≠⊤ := by
      simp [orderedHermitePDF,orderedChamber,hx]
    rw [← lintegral_const_mul' _ _ hfin]
    have he (y : Fin (n+2)→ℝ) : hermiteJointIntegrand α f (x,y)=
        (arrowChamber x).indicator (fun z=>orderedHermitePDF α x*
          (ENNReal.ofReal |(arrowDerivative x z).det| * F (arrowCoordinates x z))) y := by
      by_cases hy : y∈arrowChamber x
      · have hdom : (x,y)∈hermiteJointDomain n := hy
        rw [hermiteJointIntegrand,Set.indicator_of_mem hdom,Set.indicator_of_mem hy]
        change ENNReal.ofReal (dixonVandermonde y*Real.exp (-hermiteEnergy y/2)*
          dixonAndersonWeight y (fun _=>α) x/
          (hermiteOrderedZ α (n+1)*Real.sqrt (2*Real.pi)*(Real.Gamma α)^(n+1)))*
          f (spectrumSignature (y,dixonMap y x))=
            orderedHermitePDF α x*(ENNReal.ofReal |(arrowDerivative x y).det| *
              (arrowEntryPDF α (arrowCoordinates x y)*f (arrowSignature x (arrowCoordinates x y))))
        rw [← hermiteArrow_density α hα hx hy,← arrowSignature_coordinates hx hy]
        ac_rfl
      · simp [hermiteJointIntegrand,hermiteJointDomain,hy]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_arrowChamber x)]
  · have he (y : Fin (n+2)→ℝ) : hermiteJointIntegrand α f (x,y)=0 := by
      have hy : y∉arrowChamber x := fun hy=>hx (strictMono_interlacing (strictMono_arrowChamber hy) hy)
      simp [hermiteJointIntegrand,hermiteJointDomain,hy]
    simp_rw [he,lintegral_zero,orderedHermitePDF,Set.indicator_of_notMem (show x∉orderedChamber _ from hx),zero_mul]

private theorem hermiteDirichlet_inner {n : ℕ} (α : ℝ) (hα : 0<α)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞) (hf : Measurable f)
    (y : Fin (n+2)→ℝ) :
    (∫⁻ x,hermiteJointIntegrand α f (x,y))=
      orderedHermitePDF α y*(∫⁻ u,dirichletPDF (fun _=>α) u*f (spectrumSignature (y,u))) := by
  classical
  by_cases hy : StrictMono y
  · let F : (Fin (n+1)→ℝ)→ℝ≥0∞ := fun u=>dirichletPDF (fun _=>α) u*f (spectrumSignature (y,u))
    have hF : Measurable F := (measurable_dirichletPDF _).mul
      (hf.comp ((continuous_spectrumSignature (n+1)).measurable.comp (measurable_const.prodMk measurable_id)))
    have hs : (∫⁻ u,F u)=∫⁻ u in openDirichletSimplex (n+1),F u := by
      rw [← lintegral_indicator (measurableSet_openDirichletSimplex _)]
      apply lintegral_congr
      intro u
      by_cases hu : u∈openDirichletSimplex (n+1) <;> simp [hu,F,dirichletPDF]
    have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure (Fin (n+1)→ℝ)) (measurableSet_dixonInterlacing y)
        (fun x _=>(hasFDerivAt_dixonMap y x).hasFDerivWithinAt)
        (dixonMap_injOn hy) F
    rw [dixonMap_image_simplex hy] at hchange
    change _=orderedHermitePDF α y*(∫⁻ u,F u)
    rw [hs,hchange]
    have hfin : orderedHermitePDF α y≠⊤ := by
      simp [orderedHermitePDF,orderedChamber,hy]
    rw [← lintegral_const_mul' _ _ hfin]
    have he (x : Fin (n+1)→ℝ) : hermiteJointIntegrand α f (x,y)=
        (dixonInterlacing y).indicator (fun z=>orderedHermitePDF α y*
          (ENNReal.ofReal |(dixonDerivative y z).det| * F (dixonMap y z))) x := by
      by_cases hx : x∈dixonInterlacing y
      · have hdom : (x,y)∈hermiteJointDomain n := hx
        rw [hermiteJointIntegrand,Set.indicator_of_mem hdom,Set.indicator_of_mem hx]
        change ENNReal.ofReal (dixonVandermonde y*Real.exp (-hermiteEnergy y/2)*
          dixonAndersonWeight y (fun _=>α) x/
          (hermiteOrderedZ α (n+1)*Real.sqrt (2*Real.pi)*(Real.Gamma α)^(n+1)))*
          f (spectrumSignature (y,dixonMap y x))=
            orderedHermitePDF α y*(ENNReal.ofReal |(dixonDerivative y x).det| *
              (dirichletPDF (fun _=>α) (dixonMap y x)*f (spectrumSignature (y,dixonMap y x))))
        rw [hermiteDirichlet_density α hα hy hx]
        ac_rfl
      · simp [hermiteJointIntegrand,hermiteJointDomain,arrowChamber,hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_dixonInterlacing y)]
  · have he (x : Fin (n+1)→ℝ) : hermiteJointIntegrand α f (x,y)=0 := by
      have hx : y∉arrowChamber x := fun hx=>hy (strictMono_arrowChamber hx)
      simp [hermiteJointIntegrand,hermiteJointDomain,hx]
    simp_rw [he,lintegral_zero,orderedHermitePDF,Set.indicator_of_notMem (show y∉orderedChamber _ from hy),zero_mul]

/-- The all-beta arrow transition of the normalized Hermite density and
the independent endpoint Dirichlet law. -/
theorem hermiteArrow_transport {n : ℕ} (α : ℝ) (hα : 0<α)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,orderedHermitePDF α x*(∫⁻ a,arrowEntryPDF α a*f (arrowSignature x a)))=
      ∫⁻ y,orderedHermitePDF α y*(∫⁻ u,dirichletPDF (fun _=>α) u*f (spectrumSignature (y,u))) := by
  simp_rw [← hermiteArrow_inner α hα f hf,← hermiteDirichlet_inner α hα f hf]
  exact lintegral_lintegral_swap (measurable_hermiteJointIntegrand α f hf).aemeasurable

private theorem hermiteBorder_inner {n : ℕ} (α : ℝ) (hα : 0<α)
    (f : ((Fin (n+3)→ℝ)×(Fin (n+2)→ℝ))→ℝ≥0∞) (hf : Measurable f)
    (x : Fin (n+1)→ℝ) :
    (∫⁻ u, (∫⁻ p : ℝ×ℝ,f (borderSignature n (spectrumSignature (x,u),p))
      ∂((gaussianReal 0 1).prod (gammaMeasure (((n+1:ℕ):ℝ)*α) 1)))
      ∂dirichletLaw (fun _ : Fin (n+1)=>α))=
      ∫⁻ a,arrowEntryPDF α a*f (arrowSignature x a) := by
  let D := dirichletLaw (fun _ : Fin (n+1)=>α)
  let R := gammaMeasure (((n+1:ℕ):ℝ)*α) 1
  let M := gaussianReal 0 1
  let V := Measure.pi (fun _ : Fin (n+1)=>gammaMeasure α 1)
  let F : (Fin (n+2)→ℝ)→ℝ≥0∞ := fun a=>f (arrowSignature x a)
  haveI : IsProbabilityMeasure D := dirichletLaw_probability _ (fun _=>hα)
  haveI : IsProbabilityMeasure R := isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) hα) zero_lt_one
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have hF : Measurable F := hf.comp ((continuous_arrowSignature n).measurable.comp (measurable_const.prodMk measurable_id))
  have hstep (u : Fin n→ℝ) (c r : ℝ) :
      borderSignature n (spectrumSignature (x,u),(c,r))=
        arrowSignature x (Fin.snoc (dirichletRadial (u,r)) c) := by
    rw [signature_arrowBorder]
    simp [arrowSignature]
  have h1 (u : Fin n→ℝ) : (∫⁻ p : ℝ×ℝ,f (borderSignature n (spectrumSignature (x,u),p)) ∂M.prod R)=
      ∫⁻ c,∫⁻ r,F (Fin.snoc (dirichletRadial (u,r)) c) ∂R ∂M := by
    have hm : Measurable (fun p : ℝ×ℝ=>f (borderSignature n (spectrumSignature (x,u),p))) :=
      hf.comp ((continuous_borderSignature n).measurable.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [hstep]
    rfl
  change (∫⁻ u, (∫⁻ p : ℝ×ℝ,f (borderSignature n (spectrumSignature (x,u),p)) ∂M.prod R) ∂D)=_
  simp_rw [h1]
  have hFur : Measurable (fun p : ((Fin n→ℝ)×ℝ)×ℝ=>
      F (Fin.snoc (dirichletRadial (p.1.1,p.2)) p.1.2)) := by
    apply hF.comp
    apply measurable_pi_lambda
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop
  have hMeas : Measurable (fun q : (Fin n→ℝ)×ℝ=>
      ∫⁻ r,F (Fin.snoc (dirichletRadial (q.1,r)) q.2) ∂R) := hFur.lintegral_prod_right'
  have hswap := lintegral_lintegral_swap (μ:=D) (ν:=M)
    (f:=fun u c=>∫⁻ r,F (Fin.snoc (dirichletRadial (u,r)) c) ∂R) hMeas.aemeasurable
  rw [hswap]
  have h2 (c : ℝ) : (∫⁻ u,∫⁻ r,F (Fin.snoc (dirichletRadial (u,r)) c) ∂R ∂D)=
      ∫⁻ v,F (Fin.snoc v c) ∂V := by
    have hs : Measurable (fun v : Fin (n+1)→ℝ=>F (Fin.snoc v c)) := by
      apply hF.comp
      apply measurable_pi_lambda
      intro i
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop
    have hm : Measurable (fun p : (Fin n→ℝ)×ℝ=>F (Fin.snoc (dirichletRadial p) c)) :=
      hs.comp (measurable_dirichletRadial n)
    rw [← lintegral_prod _ hm.aemeasurable,← lintegral_map hs (measurable_dirichletRadial n)]
    have h := gammaDirichlet_radialLaw (fun _ : Fin (n+1)=>α) (fun _=>hα)
    simpa only [D,R,V,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      congrArg (fun μ=>∫⁻ v,F (Fin.snoc v c) ∂μ) h
  simp_rw [h2]
  have hm : Measurable (fun p : (Fin (n+1)→ℝ)×ℝ=>F (Fin.snoc p.1 p.2)) := by
    apply hF.comp
    apply measurable_pi_lambda
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop
  rw [← lintegral_prod_symm _ hm.aemeasurable]
  rw [arrowEntry_lintegral α hα n F hF]

def hermiteSignatureLaw (α : ℝ) (n : ℕ) :
    Measure ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)) :=
  Measure.map spectrumSignature ((orderedHermiteLaw α (n+1)).prod (dirichletLaw (fun _=>α)))

theorem hermiteSignatureLaw_transition (α : ℝ) (hα : 0<α) (n : ℕ) :
    Measure.map (borderSignature n) ((hermiteSignatureLaw α n).prod
      ((gaussianReal 0 1).prod (gammaMeasure (((n+1:ℕ):ℝ)*α) 1)))=hermiteSignatureLaw α (n+1) := by
  let D := dirichletLaw (fun _ : Fin (n+1)=>α)
  let O := orderedHermiteLaw α (n+1)
  let R := (gaussianReal 0 1).prod (gammaMeasure (((n+1:ℕ):ℝ)*α) 1)
  haveI : IsProbabilityMeasure D := dirichletLaw_probability _ (fun _=>hα)
  haveI : IsProbabilityMeasure (gammaMeasure (((n+1:ℕ):ℝ)*α) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) hα) zero_lt_one
  have hM := Measure.map_prod_map (O.prod D) R
    (continuous_spectrumSignature n).measurable (measurable_id : Measurable (id : ℝ×ℝ→ℝ×ℝ))
  rw [Measure.map_id] at hM
  have hp : Measurable (Prod.map (spectrumSignature (n:=n)) (id : ℝ×ℝ→ℝ×ℝ)) :=
    (continuous_spectrumSignature n).measurable.prodMap measurable_id
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ z,f z ∂Measure.map (borderSignature n) ((Measure.map spectrumSignature (O.prod D)).prod R))=_
  rw [hM,Measure.map_map (continuous_borderSignature n).measurable hp,
    lintegral_map hf ((continuous_borderSignature n).measurable.comp hp)]
  have hm : Measurable (fun p : ((Fin (n+1)→ℝ)×(Fin n→ℝ))×(ℝ×ℝ)=>
      f (borderSignature n (spectrumSignature p.1,p.2))) := hf.comp ((continuous_borderSignature n).measurable.comp hp)
  change (∫⁻ p,f (borderSignature n (spectrumSignature p.1,p.2)) ∂(O.prod D).prod R)=_
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  change (∫⁻ x : Fin (n+1)→ℝ,∫⁻ u : Fin n→ℝ,∫⁻ p : ℝ×ℝ,
      f (borderSignature n (spectrumSignature (x,u),p))
      ∂((gaussianReal 0 1).prod (gammaMeasure (((n+1:ℕ):ℝ)*α) 1))
      ∂(dirichletLaw (fun _ : Fin (n+1)=>α)) ∂O)=_
  simp_rw [hermiteBorder_inner α hα f hf]
  have hm' : Measurable (fun p : (Fin (n+1)→ℝ)×(Fin (n+2)→ℝ)=>
      arrowEntryPDF α p.2*f (arrowSignature p.1 p.2)) :=
    ((measurable_arrowEntryPDF α n).comp measurable_snd).mul (hf.comp (continuous_arrowSignature n).measurable)
  change (∫⁻ x,(∫⁻ a,arrowEntryPDF α a*f (arrowSignature x a)) ∂volume.withDensity (orderedHermitePDF α))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_orderedHermitePDF α) hm'.lintegral_prod_right']
  change (∫⁻ x,orderedHermitePDF α x*(∫⁻ a,arrowEntryPDF α a*f (arrowSignature x a)))=_
  rw [hermiteArrow_transport α hα f hf]
  unfold hermiteSignatureLaw
  rw [lintegral_map hf (continuous_spectrumSignature (n+1)).measurable]
  change _=∫⁻ p,f (spectrumSignature p) ∂
    (volume.withDensity (orderedHermitePDF α)).prod (volume.withDensity (dirichletPDF (fun _=>α)))
  have hfs : Measurable (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>f (spectrumSignature p)) :=
    hf.comp (continuous_spectrumSignature _).measurable
  rw [prod_withDensity (measurable_orderedHermitePDF α) (measurable_dirichletPDF _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfs]
  have hm'' : Measurable (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>
      orderedHermitePDF α p.1*dirichletPDF (fun _=>α) p.2*f (spectrumSignature p)) := by fun_prop
  change _=∫⁻ p,orderedHermitePDF α p.1*dirichletPDF (fun _=>α) p.2*f (spectrumSignature p) ∂volume.prod volume
  rw [lintegral_prod _ hm''.aemeasurable]
  apply lintegral_congr
  intro y
  simp_rw [mul_assoc]
  rw [lintegral_const_mul'' _ (by fun_prop)]

end TruthMines.Core.Probability.GaussianSpectral
