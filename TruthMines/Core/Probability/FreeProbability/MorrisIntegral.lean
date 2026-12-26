/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.MorrisCoordinates

/-! # The multiple Cauchy integral

The real symmetric-charge Morris integral follows from the positive
arrow-coordinate version of the Dixon-Anderson rank recursion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Real Finset Matrix
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.Probability.GaussianSpectral

private theorem radialProduct_pos {n : ℕ} (x : Fin n→ℝ) : 0<radialProduct x := by
  unfold radialProduct
  positivity

@[fun_prop]
theorem measurable_radialProduct {n : ℕ} : Measurable (radialProduct (n:=n)) := by
  unfold radialProduct
  fun_prop

private theorem measurableSet_positiveOrthant (n : ℕ) : MeasurableSet (positiveOrthant n) := by
  rw [show positiveOrthant n=⋂ i:Fin n,{v | 0<v i} by ext v;simp [positiveOrthant]]
  exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem powerPi_density (n : ℕ) (a : ℝ) :
    powerPi n a=(volume : Measure (Fin n→ℝ)).withDensity
      ((positiveOrthant n).indicator (fun v=>ENNReal.ofReal (∏ i,v i^(a-1)))) := by
  let f : Fin n→ℝ→ℝ≥0∞ := fun _=>positivePowerPDF a
  have hσ (i : Fin n) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) :=
    positivePowerSigmaFinite a
  have h := @finite_pi_withDensity (Fin n) ℝ inferInstance inferInstance
    (volume : Measure ℝ) inferInstance f (fun _=>measurable_positivePowerPDF a) hσ
  rw [show powerPi n a=Measure.pi (fun i=>(volume : Measure ℝ).withDensity (f i)) by rfl,
    h,← volume_pi]
  congr 1
  funext v
  by_cases hv : v∈positiveOrthant n
  · simp only [Set.indicator_of_mem hv,f,positivePowerPDF]
    have hvi (i : Fin n) : v i∈Ioi (0:ℝ) := hv i
    simp_rw [Set.indicator_of_mem (hvi _)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>Real.rpow_nonneg (hv i).le _)]
  · obtain ⟨i,hi⟩ : ∃ i : Fin n,¬0<v i := by simpa [positiveOrthant,not_forall] using hv
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,positivePowerPDF,hi]),
      Set.indicator_of_notMem hv]

private theorem orthant_radial_lintegral {n : ℕ} (a q : ℝ) (b : Fin n→ℝ)
    (ha : 0<a) (hq : (n:ℝ)*a<q) (hb : ∀ i,0<b i) :
    (∫⁻ v in positiveOrthant n,
      ENNReal.ofReal (∏ i,v i^(a-1))*ENNReal.ofReal ((1+∑ i,v i/b i)^(-q)))=
      ENNReal.ofReal ((∏ i,(b i)^a*Real.Gamma a)*Real.Gamma (q-(n:ℝ)*a)/Real.Gamma q) := by
  rw [← powerPi_radial a q b ha hq hb,powerPi_density]
  have hm : Measurable (fun v : Fin n→ℝ=>ENNReal.ofReal (∏ i,v i^(a-1))) := by fun_prop
  have hs : Measurable (fun v=>ENNReal.ofReal ((1+scaledSum b v)^(-q))) := by unfold scaledSum; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm.indicator (measurableSet_positiveOrthant _)) hs,
    ← lintegral_indicator (measurableSet_positiveOrthant _)]
  apply lintegral_congr
  intro v
  by_cases hv : v∈positiveOrthant n
  · simp only [Set.indicator_of_mem hv,Pi.mul_apply,scaledSum]
    have he (i : Fin n) : max (v i) 0=v i := max_eq_left (hv i).le
    change ENNReal.ofReal (∏ i,v i^(a-1))*ENNReal.ofReal ((1+∑ i,v i/b i)^(-q))=
      ENNReal.ofReal (∏ i,v i^(a-1))*ENNReal.ofReal ((1+∑ i,max (v i) 0/b i)^(-q))
    simp_rw [he]
  · simp [hv]

private def arrowCauchyIntegrand {n : ℕ} (a q : ℝ) (x : Fin (n+1)→ℝ)
    (p : (Fin (n+1)→ℝ)×ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i,p.1 i^(a-1)) *
    ENNReal.ofReal ((radialProduct x*
      ((p.2-arrowRadialShift x p.1)^2+(1+arrowRadialSum x p.1)^2))^(-q))

private theorem measurable_arrowCauchyIntegrand {n : ℕ} (a q : ℝ) (x : Fin (n+1)→ℝ) :
    Measurable (arrowCauchyIntegrand a q x) := by
  unfold arrowCauchyIntegrand arrowRadialShift arrowRadialSum
  fun_prop

private theorem arrowCauchy_factor {n : ℕ} (a q : ℝ) (x : Fin (n+1)→ℝ)
    (ha : 0<a) (hq : 1/2<q) (hqa : ((n+1:ℕ):ℝ)*a<2*q-1) :
    (∫⁻ z in positiveArrowEntries n,arrowCauchyIntegrand a q x (simplexSplit (n+1) z))=
      ENNReal.ofReal (radialProduct x^(a-q)* (Real.Gamma a)^(n+1)*
        scalarCauchyPowerConstant q*Real.Gamma (2*q-1-((n+1:ℕ):ℝ)*a)/Real.Gamma (2*q-1)) := by
  let F := arrowCauchyIntegrand a q x
  let T := (positiveOrthant (n+1)) ×ˢ (univ : Set ℝ)
  have hT : MeasurableSet T := (measurableSet_positiveOrthant _).prod MeasurableSet.univ
  have hF : Measurable F := measurable_arrowCauchyIntegrand _ _ _
  have he : (positiveArrowEntries n).indicator (fun z=>F (simplexSplit (n+1) z))=
      fun z=>(T.indicator F) (simplexSplit (n+1) z) := by
    funext z
    have hs : simplexSplit (n+1) z=((fun i=>z i.castSucc),z (Fin.last (n+1))) := by
      apply Prod.ext
      · ext i; simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]; rfl
      · simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]
    have hz : z∈positiveArrowEntries n ↔ simplexSplit (n+1) z∈T := by
      rw [hs]
      simp [T,positiveOrthant,positiveArrowEntries]
    by_cases h : z∈positiveArrowEntries n
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hz.mp h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hT=>h (hz.mpr hT))]
  change (∫⁻ z in positiveArrowEntries n,F (simplexSplit (n+1) z))=_
  rw [← lintegral_indicator (measurableSet_positiveArrowEntries _),he,
    (simplexSplit_preserving (n+1)).lintegral_comp (hF.indicator hT)]
  change (∫⁻ p,T.indicator F p ∂((volume : Measure (Fin (n+1)→ℝ)).prod (volume : Measure ℝ)))=_
  rw [lintegral_prod _ (hF.indicator hT).aemeasurable]
  have hi (v : Fin (n+1)→ℝ) : (∫⁻ c : ℝ,T.indicator F (v,c))=
      (positiveOrthant (n+1)).indicator (fun v=>ENNReal.ofReal (∏ i,v i^(a-1))*
        ENNReal.ofReal (radialProduct x^(-q)* (1+arrowRadialSum x v)^(1-2*q)*
          scalarCauchyPowerConstant q)) v := by
    by_cases hv : v∈positiveOrthant (n+1)
    · have hr : 0<1+arrowRadialSum x v := by
        unfold arrowRadialSum
        have hs : 0≤∑ i,v i/(1+(x i)^2) := Finset.sum_nonneg fun i _=>div_nonneg (hv i).le (by positivity)
        linarith
      have hval (c : ℝ) : T.indicator F (v,c)=ENNReal.ofReal (∏ i,v i^(a-1))*
          ENNReal.ofReal ((radialProduct x*((1+arrowRadialSum x v)^2+(c-arrowRadialShift x v)^2))^(-q)) := by
        simp [T,hv,F,arrowCauchyIntegrand,add_comm]
      simp_rw [hval]
      rw [lintegral_const_mul'' _ (by fun_prop),
        scalarSchur_cauchy_lintegral _ _ _ _ (radialProduct_pos x) hr hq,Set.indicator_of_mem hv]
    · have hz (c : ℝ) : T.indicator F (v,c)=0 := by simp [T,hv]
      simp_rw [hz,lintegral_zero,Set.indicator_of_notMem hv]
  simp_rw [hi]
  rw [lintegral_indicator (measurableSet_positiveOrthant _)]
  let C := radialProduct x^(-q)*scalarCauchyPowerConstant q
  have hC : 0<C := mul_pos (Real.rpow_pos_of_pos (radialProduct_pos x) _) (by
    unfold scalarCauchyPowerConstant
    exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
  have hE (v : Fin (n+1)→ℝ) :
      ENNReal.ofReal (∏ i,v i^(a-1))*
        ENNReal.ofReal (radialProduct x^(-q)*(1+arrowRadialSum x v)^(1-2*q)*scalarCauchyPowerConstant q)=
      ENNReal.ofReal C*(ENNReal.ofReal (∏ i,v i^(a-1))*
        ENNReal.ofReal ((1+∑ i,v i/(1+(x i)^2))^(-(2*q-1)))) := by
    rw [mul_left_comm (ENNReal.ofReal C),← ENNReal.ofReal_mul hC.le]
    congr 1
    unfold C arrowRadialSum
    rw [show -(2*q-1)=1-2*q by ring]
    ring
  simp_rw [hE]
  rw [lintegral_const_mul'' _ (by fun_prop),orthant_radial_lintegral a (2*q-1)
    (fun i=>1+(x i)^2) ha hqa (fun _=>by positivity),
    ← ENNReal.ofReal_mul hC.le]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Real.finsetProd_rpow _ _ (fun i _=>by positivity) a]
  change radialProduct x^(-q)*scalarCauchyPowerConstant q*
    (radialProduct x^a*Real.Gamma a^(n+1)*Real.Gamma (2*q-1-((n+1:ℕ):ℝ)*a)/Real.Gamma (2*q-1))=_
  rw [show radialProduct x^(a-q)=radialProduct x^(-q)*radialProduct x^a by
    rw [← Real.rpow_add (radialProduct_pos x)];congr 1;ring]
  ring


/-- The multiple Cauchy weight at shape q, interaction β=2α. -/
def cauchyBetaWeight {n : ℕ} (α q : ℝ) (x : Fin n→ℝ) : ℝ :=
  dixonVandermonde x^(2*α)*radialProduct x^(-q)

theorem cauchyBetaWeight_nonneg {n : ℕ} (α q : ℝ) (x : Fin n→ℝ) :
    0≤cauchyBetaWeight α q x := by
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (radialProduct_pos x).le _)

@[fun_prop]
theorem measurable_cauchyBetaWeight {n : ℕ} (α q : ℝ) :
    Measurable (cauchyBetaWeight (n:=n) α q) := by
  unfold cauchyBetaWeight dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

private def morrisJointDomain (n : ℕ) : Set ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)) :=
  {p | p.2∈dixonInterlacing p.1}

private theorem measurableSet_morrisJointDomain (n : ℕ) : MeasurableSet (morrisJointDomain n) := by
  rw [show morrisJointDomain n=⋂ i:Fin (n+1),{p | p.1 i.castSucc<p.2 i}∩{p | p.2 i<p.1 i.succ} by
    ext p;simp [morrisJointDomain,dixonInterlacing]]
  exact MeasurableSet.iInter fun i=>
    (measurableSet_lt ((measurable_pi_apply i.castSucc).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i.succ).comp measurable_fst))

private def morrisJointWeight {n : ℕ} (α q : ℝ) (p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)) : ℝ :=
  radialProduct p.1^(-q)*dixonVandermonde p.1*dixonAndersonWeight p.1 (fun _=>α) p.2

private def morrisJointIntegrand {n : ℕ} (α q : ℝ) : ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ))→ℝ≥0∞ :=
  (morrisJointDomain n).indicator (fun p=>ENNReal.ofReal (morrisJointWeight α q p))

private theorem measurable_morrisJointIntegrand {n : ℕ} (α q : ℝ) :
    Measurable (morrisJointIntegrand (n:=n) α q) := by
  unfold morrisJointIntegrand
  apply Measurable.indicator _ (measurableSet_morrisJointDomain _)
  unfold morrisJointWeight dixonAndersonWeight dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

private def morrisLeftFactor (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma α^(n+2)/Real.Gamma (((n+2:ℕ):ℝ)*α)

private theorem morrisLeftFactor_pos (n : ℕ) (α : ℝ) (hα : 0<α) :
    0<morrisLeftFactor n α :=
  div_pos (pow_pos (Real.Gamma_pos_of_pos hα) _) (Real.Gamma_pos_of_pos (mul_pos (by positivity) hα))

private theorem morrisJoint_innerLeft (n : ℕ) (α q : ℝ) (hα : 0<α) (y : Fin (n+2)→ℝ) :
    (∫⁻ x : Fin (n+1)→ℝ,morrisJointIntegrand α q (y,x))=
      (orderedChamber (n+2)).indicator (fun y=>ENNReal.ofReal (morrisLeftFactor n α)*
        ENNReal.ofReal (cauchyBetaWeight α q y)) y := by
  by_cases hy : StrictMono y
  · let A := radialProduct y^(-q)*dixonVandermonde y
    have hA : 0<A := mul_pos (Real.rpow_pos_of_pos (radialProduct_pos y) _) (dixonVandermonde_pos hy)
    have he (x : Fin (n+1)→ℝ) : morrisJointIntegrand α q (y,x)=
        (dixonInterlacing y).indicator (fun x=>ENNReal.ofReal (A*dixonAndersonWeight y (fun _=>α) x)) x := by
      by_cases hx : x∈dixonInterlacing y <;> simp [morrisJointIntegrand,morrisJointDomain,hx,morrisJointWeight,A]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_dixonInterlacing _),
      Set.indicator_of_mem (show y∈orderedChamber _ from hy)]
    simp_rw [ENNReal.ofReal_mul hA.le]
    have hm : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (dixonAndersonWeight y (fun _=>α) x)) :=
      ENNReal.measurable_ofReal.comp (measurable_dixonAndersonWeight _ _)
    rw [lintegral_const_mul'' _ hm.aemeasurable,dixonAnderson_lintegral hy (fun _=>α) (fun _=>hα),
      dixonPairPower_const hy]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul]
    change ENNReal.ofReal A*ENNReal.ofReal (dixonVandermonde y^(2*α-1)*morrisLeftFactor n α)=_
    rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul (morrisLeftFactor_pos n α hα).le]
    congr 1
    have hv := dixonVandermonde_pos hy
    have he' : dixonVandermonde y*dixonVandermonde y^(2*α-1)=dixonVandermonde y^(2*α) := by
      calc
        _=dixonVandermonde y^(1:ℝ)*dixonVandermonde y^(2*α-1) := by rw [Real.rpow_one]
        _=_ := by rw [← Real.rpow_add hv]; congr 1; ring
    unfold A cauchyBetaWeight
    rw [← he']
    ring
  · have he (x : Fin (n+1)→ℝ) : morrisJointIntegrand α q (y,x)=0 := by
      have hx : x∉dixonInterlacing y := fun hx=>hy (strictMono_arrowChamber (show y∈arrowChamber x from hx))
      simp [morrisJointIntegrand,morrisJointDomain,hx]
    simp_rw [he,lintegral_zero,Set.indicator_of_notMem (show y∉orderedChamber _ from hy)]

private theorem arrowCauchy_density {n : ℕ} (α q : ℝ)
    {x : Fin (n+1)→ℝ} (hx : StrictMono x) {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    ENNReal.ofReal (morrisJointWeight α q (y,x))=
      ENNReal.ofReal (dixonVandermonde x^(2*α))*
      (ENNReal.ofReal |(arrowDerivative x y).det| *
        arrowCauchyIntegrand α q x (simplexSplit (n+1) (arrowCoordinates x y))) := by
  have hΔx := dixonVandermonde_pos hx
  have hΔy := dixonVandermonde_pos (strictMono_arrowChamber hy)
  have hsplit : simplexSplit (n+1) (arrowCoordinates x y)=(arrowCoupling x y,arrowTrace x y) := by
    rw [← (simplexSplit (n+1)).apply_symm_apply (arrowCoupling x y,arrowTrace x y),simplexSplit_symm]
    rfl
  rw [hsplit,arrowCauchyIntegrand,← arrow_radialProduct hx y,arrowJacobian_abs hx hy]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (arrowCoupling_pos hx hy i).le _),
    ← ENNReal.ofReal_mul (div_nonneg hΔy.le hΔx.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hΔx.le _)]
  congr 1
  have hpow : dixonVandermonde x^(2*α)=dixonVandermonde x^(2*(α-1))*dixonVandermonde x^2 := by
    rw [← Real.rpow_natCast (dixonVandermonde x) 2,← Real.rpow_add hΔx]; congr 1; ring
  have hcross : (∏ i,∏ j,|x i-y j|^(α-1))=∏ j,∏ i,|y j-x i|^(α-1) := by
    rw [Finset.prod_comm]
    simp_rw [abs_sub_comm]
  unfold morrisJointWeight dixonAndersonWeight
  dsimp only
  rw [arrowCouplingPower hx hy α,hpow,hcross]
  field_simp [hΔx.ne',(Real.rpow_pos_of_pos hΔx (2*(α-1))).ne']
  <;> ring

private def morrisRightFactor (n : ℕ) (α q : ℝ) : ℝ :=
  Real.Gamma α^(n+1)*scalarCauchyPowerConstant q*
    Real.Gamma (2*q-1-((n+1:ℕ):ℝ)*α)/Real.Gamma (2*q-1)

private theorem morrisRightFactor_pos (n : ℕ) (α q : ℝ) (hα : 0<α)
    (hq : 1/2<q) (hqa : ((n+1:ℕ):ℝ)*α<2*q-1) : 0<morrisRightFactor n α q := by
  unfold morrisRightFactor scalarCauchyPowerConstant
  exact div_pos (mul_pos (mul_pos (pow_pos (Real.Gamma_pos_of_pos hα) _)
    (div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))) (Real.Gamma_pos_of_pos (sub_pos.mpr hqa)))
    (Real.Gamma_pos_of_pos (by linarith))

private theorem morrisJoint_innerRight (n : ℕ) (α q : ℝ) (hα : 0<α)
    (hq : 1/2<q) (hqa : ((n+1:ℕ):ℝ)*α<2*q-1) (x : Fin (n+1)→ℝ) :
    (∫⁻ y : Fin (n+2)→ℝ,morrisJointIntegrand α q (y,x))=
      (orderedChamber (n+1)).indicator (fun x=>ENNReal.ofReal (morrisRightFactor n α q)*
        ENNReal.ofReal (cauchyBetaWeight α (q-α) x)) x := by
  by_cases hx : StrictMono x
  · let F : (Fin (n+2)→ℝ)→ℝ≥0∞ := fun a=>arrowCauchyIntegrand α q x (simplexSplit (n+1) a)
    have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure (Fin (n+2)→ℝ)) (measurableSet_arrowChamber x)
        (fun y _=>(hasFDerivAt_arrowCoordinates x y).hasFDerivWithinAt)
        (arrowCoordinates_injOn hx) F
    rw [arrowCoordinates_image hx] at hchange
    have he (y : Fin (n+2)→ℝ) : morrisJointIntegrand α q (y,x)=
        (arrowChamber x).indicator (fun z=>ENNReal.ofReal (dixonVandermonde x^(2*α))*
          (ENNReal.ofReal |(arrowDerivative x z).det| * F (arrowCoordinates x z))) y := by
      by_cases hy : y∈arrowChamber x
      · rw [morrisJointIntegrand,Set.indicator_of_mem (show (y,x)∈morrisJointDomain n from hy),
          Set.indicator_of_mem hy]
        exact arrowCauchy_density α q hx hy
      · have hd : (y,x)∉morrisJointDomain n := hy
        rw [morrisJointIntegrand,Set.indicator_of_notMem hd,Set.indicator_of_notMem hy]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_arrowChamber _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← hchange,Set.indicator_of_mem (show x∈orderedChamber _ from hx)]
    change ENNReal.ofReal (dixonVandermonde x^(2*α))*
      (∫⁻ z in positiveArrowEntries n,arrowCauchyIntegrand α q x (simplexSplit (n+1) z))=_
    rw [arrowCauchy_factor α q x hα hq hqa,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (dixonVandermonde_pos hx).le _),
      ← ENNReal.ofReal_mul (morrisRightFactor_pos n α q hα hq hqa).le]
    congr 1
    unfold morrisRightFactor cauchyBetaWeight
    rw [show -(q-α)=α-q by ring]
    ring
  · have he (y : Fin (n+2)→ℝ) : morrisJointIntegrand α q (y,x)=0 := by
      have hy : y∉arrowChamber x := fun hy=>hx (strictMono_interlacing (strictMono_arrowChamber hy) hy)
      exact Set.indicator_of_notMem (show (y,x)∉morrisJointDomain n from hy) _
    simp_rw [he,lintegral_zero,Set.indicator_of_notMem (show x∉orderedChamber _ from hx)]

/-- Exact positive-interaction ordered Cauchy integral recurrence. -/
private theorem cauchyBeta_ordered_recurrence (n : ℕ) (α q : ℝ) (hα : 0<α)
    (hq : 1/2<q) (hqa : ((n+1:ℕ):ℝ)*α<2*q-1) :
    (∫⁻ y in orderedChamber (n+2),ENNReal.ofReal (cauchyBetaWeight α q y))=
      ENNReal.ofReal (morrisRightFactor n α q/morrisLeftFactor n α)*
        (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (cauchyBetaWeight α (q-α) x)) := by
  let L := morrisLeftFactor n α
  let R := morrisRightFactor n α q
  have hL := morrisLeftFactor_pos n α hα
  have hR := morrisRightFactor_pos n α q hα hq hqa
  have hswap := lintegral_lintegral_swap
    (μ:=(volume : Measure (Fin (n+2)→ℝ))) (ν:=(volume : Measure (Fin (n+1)→ℝ)))
    (f:=fun y x=>morrisJointIntegrand α q (y,x))
    (measurable_morrisJointIntegrand (n:=n) α q).aemeasurable
  simp_rw [morrisJoint_innerLeft n α q hα,morrisJoint_innerRight n α q hα hq hqa] at hswap
  have hm₁ : Measurable (fun y : Fin (n+2)→ℝ=>ENNReal.ofReal (cauchyBetaWeight α q y)) :=
    ENNReal.measurable_ofReal.comp (measurable_cauchyBetaWeight _ _)
  have hm₂ : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (cauchyBetaWeight α (q-α) x)) :=
    ENNReal.measurable_ofReal.comp (measurable_cauchyBetaWeight _ _)
  rw [lintegral_indicator (measurableSet_orderedChamber (n+2)),
    lintegral_indicator (measurableSet_orderedChamber (n+1)),
    lintegral_const_mul'' _ hm₁.aemeasurable,lintegral_const_mul'' _ hm₂.aemeasurable] at hswap
  have he : ENNReal.ofReal L⁻¹*ENNReal.ofReal L=1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal L⁻¹*(ENNReal.ofReal L*
      (∫⁻ y in orderedChamber (n+2),ENNReal.ofReal (cauchyBetaWeight α q y))) := by rw [← mul_assoc,he,one_mul]
    _=ENNReal.ofReal L⁻¹*(ENNReal.ofReal R*
      (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (cauchyBetaWeight α (q-α) x))) := by rw [hswap]
    _=_ := by rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]; simp [L,R,div_eq_mul_inv,mul_comm]


private theorem scalarCauchy_duplication (q : ℝ) (hq : 1/2<q) :
    scalarCauchyPowerConstant q/Real.Gamma (2*q-1)=
      Real.pi*(2:ℝ)^(2-2*q)/Real.Gamma q^2 := by
  have hG := (Real.Gamma_pos_of_pos (show 0<q by linarith)).ne'
  have hG' := (Real.Gamma_pos_of_pos (show 0<2*q-1 by linarith)).ne'
  have hd := Real.Gamma_mul_Gamma_add_half (q-1/2)
  rw [show q-1/2+1/2=q by ring,show 2*(q-1/2)=2*q-1 by ring,
    show 1-(2*q-1)=2-2*q by ring] at hd
  have hΓ : Real.Gamma (q-1/2)=
      Real.Gamma (2*q-1)*(2:ℝ)^(2-2*q)*Real.sqrt Real.pi/Real.Gamma q :=
    (eq_div_iff hG).2 hd
  unfold scalarCauchyPowerConstant
  rw [hΓ]
  calc
    _=(Real.sqrt Real.pi*Real.sqrt Real.pi)*(2:ℝ)^(2-2*q)/Real.Gamma q^2*
        (Real.Gamma (2*q-1)/Real.Gamma (2*q-1)) := by ring
    _=_ := by rw [div_self hG',mul_one,← pow_two,Real.sq_sqrt Real.pi_pos.le]

private def morrisOrderedFactor (α s : ℝ) (j : ℕ) : ℝ :=
  Real.Gamma (((j:ℝ)+1)*α)*Real.Gamma (1+2*s+(j:ℝ)*α)/
    (Real.Gamma α*Real.Gamma (1+s+(j:ℝ)*α)^2)

/-- Full normalization of the multiple Cauchy integral. -/
def morrisGammaProduct (α s : ℝ) (n : ℕ) : ℝ :=
  ∏ j : Fin n,Real.Gamma (1+2*s+(j.val:ℝ)*α)*Real.Gamma (1+((j.val:ℝ)+1)*α)/
    (Real.Gamma (1+s+(j.val:ℝ)*α)^2*Real.Gamma (1+α))

def cauchyBetaNormalizer (α s : ℝ) (n : ℕ) : ℝ :=
  Real.pi^n*(2:ℝ)^(-2*s*(n:ℝ)-α*(n:ℝ)*((n:ℝ)-1))*morrisGammaProduct α s n

private def morrisOrderedNormalizer (α s : ℝ) (n : ℕ) : ℝ :=
  Real.pi^n*(2:ℝ)^(-2*s*(n:ℝ)-α*(n:ℝ)*((n:ℝ)-1))*
    ∏ j : Fin n,morrisOrderedFactor α s j.val

private theorem morrisOrderedFactor_pos (α s : ℝ) (j : ℕ) (hα : 0<α) (hs : -1/2<s) :
    0<morrisOrderedFactor α s j := by
  have hja : 0≤(j:ℝ)*α := mul_nonneg (by positivity) hα.le
  unfold morrisOrderedFactor
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos hα) (pow_pos (Real.Gamma_pos_of_pos (by linarith)) _))

private theorem morrisOrderedNormalizer_pos (α s : ℝ) (n : ℕ) (hα : 0<α) (hs : -1/2<s) :
    0<morrisOrderedNormalizer α s n := by
  unfold morrisOrderedNormalizer
  exact mul_pos (mul_pos (pow_pos Real.pi_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
    (Finset.prod_pos fun i _=>morrisOrderedFactor_pos α s i.val hα hs)

private theorem morrisOrderedNormalizer_succ (α s : ℝ) (n : ℕ) :
    morrisOrderedNormalizer α s (n+1)=morrisOrderedNormalizer α s n*
      (Real.pi*(2:ℝ)^(-2*(s+(n:ℝ)*α))*morrisOrderedFactor α s n) := by
  unfold morrisOrderedNormalizer
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,pow_succ]
  rw [show -2*s*((n:ℝ)+1)-α*((n:ℝ)+1)*((n:ℝ)+1-1)=
    (-2*s*(n:ℝ)-α*(n:ℝ)*((n:ℝ)-1))+(-2*(s+(n:ℝ)*α)) by ring,
    Real.rpow_add (by norm_num : 0<(2:ℝ))]
  ring

private theorem morrisRatio (n : ℕ) (α s : ℝ) (hα : 0<α) (hs : -1/2<s) :
    morrisRightFactor n α (1+s+((n+1:ℕ):ℝ)*α)/morrisLeftFactor n α=
      Real.pi*(2:ℝ)^(-2*(s+((n+1:ℕ):ℝ)*α))*morrisOrderedFactor α s (n+1) := by
  let q := 1+s+((n+1:ℕ):ℝ)*α
  have hqa : 0≤((n+1:ℕ):ℝ)*α := by positivity
  have hq : 1/2<q := by dsimp [q]; linarith
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have hGt := (Real.Gamma_pos_of_pos (show 0<((n+2:ℕ):ℝ)*α by positivity)).ne'
  change morrisRightFactor n α q/morrisLeftFactor n α=_
  unfold morrisRightFactor morrisLeftFactor morrisOrderedFactor
  rw [show Real.Gamma α^(n+1)*scalarCauchyPowerConstant q*
      Real.Gamma (2*q-1-((n+1:ℕ):ℝ)*α)/Real.Gamma (2*q-1)=
      Real.Gamma α^(n+1)*Real.Gamma (2*q-1-((n+1:ℕ):ℝ)*α)*
        (scalarCauchyPowerConstant q/Real.Gamma (2*q-1)) by ring,
    scalarCauchy_duplication q hq]
  rw [show 2*q-1-((n+1:ℕ):ℝ)*α=1+2*s+((n+1:ℕ):ℝ)*α by dsimp [q];ring,
    show 2-2*q= -2*(s+((n+1:ℕ):ℝ)*α) by dsimp [q];ring,
    show ((n+2:ℕ):ℝ)=((n+1:ℕ):ℝ)+1 by push_cast;ring,
    pow_succ (Real.Gamma α) (n+1)]
  dsimp [q] at *
  field_simp [hG,hGt,(Real.Gamma_pos_of_pos (show 0<1+s+((n+1:ℕ):ℝ)*α by linarith)).ne']
  <;> ring

private theorem cauchyBeta_one (α s : ℝ) (hs : -1/2<s) :
    (∫⁻ x in orderedChamber 1,ENNReal.ofReal (cauchyBetaWeight α (1+s) x))=
      ENNReal.ofReal (scalarCauchyPowerConstant (1+s)) := by
  have hu : orderedChamber 1=univ := by
    ext x;simp only [orderedChamber,Set.mem_setOf_eq,Set.mem_univ,iff_true]
    intro i j hij
    exact (lt_irrefl i (by rwa [Subsingleton.elim j i] at hij)).elim
  rw [hu,Measure.restrict_univ]
  have he (x : Fin 1→ℝ) : cauchyBetaWeight α (1+s) x=(1+(x 0)^2)^(-(1+s)) := by
    simp [cauchyBetaWeight,dixonVandermonde,Matrix.det_unique,Matrix.vandermonde_apply,radialProduct,Fin.prod_univ_one]
  simp_rw [he]
  change (∫⁻ x : Fin 1→ℝ,ENNReal.ofReal ((1+((MeasurableEquiv.funUnique (Fin 1) ℝ) x)^2)^(-(1+s))))=_
  have h := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp
    (by fun_prop : Measurable (fun c : ℝ=>ENNReal.ofReal ((1+c^2)^(-(1+s)))))
  exact h.trans (real_cauchy_power_lintegral (1+s) (by linarith))

private theorem morrisOrdered_one (α s : ℝ) (hα : 0<α) (hs : -1/2<s) :
    morrisOrderedNormalizer α s 1=scalarCauchyPowerConstant (1+s) := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have hq : 1/2<1+s := by linarith
  have hGt := (Real.Gamma_pos_of_pos (show 0<1+2*s by linarith)).ne'
  have hd := scalarCauchy_duplication (1+s) hq
  rw [show 2*(1+s)-1=1+2*s by ring,show 2-2*(1+s)= -2*s by ring] at hd
  unfold morrisOrderedNormalizer morrisOrderedFactor
  simp only [pow_one,Nat.cast_one,mul_one,sub_self,mul_zero,sub_zero,Fin.prod_univ_one,Fin.val_zero,
    Nat.cast_zero,zero_add,zero_mul,add_zero,one_mul]
  rw [← mul_div_assoc,show Real.pi*2^(-2*s)*(Real.Gamma α*Real.Gamma (1+2*s))/
      (Real.Gamma α*Real.Gamma (1+s)^2)=
      Real.pi*2^(-2*s)/Real.Gamma (1+s)^2*Real.Gamma (1+2*s) by
        field_simp [hG,(Real.Gamma_pos_of_pos (show 0<1+s by linarith)).ne'] <;> ring,← hd]
  exact div_mul_cancel₀ _ hGt

private theorem cauchyBeta_ordered_lintegral (α s : ℝ) (hα : 0<α) (hs : -1/2<s) (n : ℕ) :
    (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (cauchyBetaWeight α (1+s+(n:ℝ)*α) x))=
      ENNReal.ofReal (morrisOrderedNormalizer α s (n+1)) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero,morrisOrdered_one α s hα hs] using cauchyBeta_one α s hs
  | succ n ih =>
    have hn : 0≤((n+1:ℕ):ℝ)*α := by positivity
    let q := 1+s+((n+1:ℕ):ℝ)*α
    have hq : 1/2<q := by dsimp [q];linarith
    have hqa : ((n+1:ℕ):ℝ)*α<2*q-1 := by dsimp [q];linarith
    change (∫⁻ x in orderedChamber (n+2),ENNReal.ofReal (cauchyBetaWeight α q x))=_
    rw [cauchyBeta_ordered_recurrence n α q hα hq hqa,
      show q-α=1+s+(n:ℝ)*α by dsimp [q];push_cast;ring,ih,
      ← ENNReal.ofReal_mul (div_nonneg (morrisRightFactor_pos n α q hα hq hqa).le
        (morrisLeftFactor_pos n α hα).le),morrisOrderedNormalizer_succ α s (n+1)]
    congr 1
    rw [morrisRatio n α s hα hs]
    ring

private theorem cauchyBetaWeight_perm {n : ℕ} (α q : ℝ) (x : Fin n→ℝ) (σ : Equiv.Perm (Fin n)) :
    cauchyBetaWeight α q (x∘σ)=cauchyBetaWeight α q x := by
  have he : radialProduct (x∘σ)=radialProduct x := by
    unfold radialProduct
    exact Equiv.prod_comp σ (fun i : Fin n=>1+(x i)^2)
  have hv : Matrix.vandermonde (x∘σ)=(Matrix.vandermonde x).submatrix σ (Equiv.refl _) := by
    ext i j : 1
    rfl
  unfold cauchyBetaWeight dixonVandermonde
  rw [he,hv,Matrix.abs_det_submatrix_equiv_equiv]

private theorem cauchyBetaWeight_collision {n : ℕ} (α q : ℝ) (hα : 0<α) (x : Fin n→ℝ)
    (hx : ¬Function.Injective x) : cauchyBetaWeight α q x=0 := by
  have hdet : (Matrix.vandermonde x).det=0 :=
    not_ne_iff.mp (fun h=>hx (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [cauchyBetaWeight,dixonVandermonde,hdet,Real.zero_rpow (by positivity : 2*α≠0)]

private theorem cauchyBetaNormalizer_factorial (α s : ℝ) (hα : 0<α) (hs : -1/2<s) (n : ℕ) :
    cauchyBetaNormalizer α s n=(n.factorial:ℝ)*morrisOrderedNormalizer α s n := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have he (j : Fin n) :
      Real.Gamma (1+2*s+(j.val:ℝ)*α)*Real.Gamma (1+((j.val:ℝ)+1)*α)/
        (Real.Gamma (1+s+(j.val:ℝ)*α)^2*Real.Gamma (1+α))=
      ((j.val:ℝ)+1)*morrisOrderedFactor α s j.val := by
    unfold morrisOrderedFactor
    rw [add_comm 1 (((j.val:ℝ)+1)*α),add_comm 1 α,
      Real.Gamma_add_one (by positivity : ((j.val:ℝ)+1)*α≠0),Real.Gamma_add_one hα.ne']
    have hj : 0≤(j.val:ℝ)*α := by positivity
    field_simp [hα.ne',hG,(Real.Gamma_pos_of_pos (show 0<1+s+(j.val:ℝ)*α by linarith)).ne']
    <;> ring
  unfold cauchyBetaNormalizer morrisGammaProduct morrisOrderedNormalizer
  simp_rw [he,Finset.prod_mul_distrib]
  rw [factorial_eq_fin_real_prod]
  ring

/-- The real multiple Cauchy integral, Forrester–Warnaar (1.19), for all
positive interactions β=2α, real symmetric charges s>-1/2, and ranks.
The shape is 1+s+(n-1)α. -/
theorem cauchyBeta_lintegral (α s : ℝ) (hα : 0<α) (hs : -1/2<s) (n : ℕ) :
    (∫⁻ x : Fin n→ℝ,ENNReal.ofReal (cauchyBetaWeight α (1+s+((n:ℝ)-1)*α) x))=
      ENNReal.ofReal (cauchyBetaNormalizer α s n) := by
  cases n with
  | zero =>
    simp [cauchyBetaWeight,dixonVandermonde,radialProduct,cauchyBetaNormalizer,morrisGammaProduct,volume_pi,Measure.pi_univ]
  | succ n =>
    rw [show ((n+1:ℕ):ℝ)-1=(n:ℝ) by push_cast;ring]
    rw [symmetric_lintegral_factorial (n+1) _ (by fun_prop)
      (fun x σ=>by rw [cauchyBetaWeight_perm])
      (fun x h=>by rw [cauchyBetaWeight_collision _ _ hα x h,ENNReal.ofReal_zero]),
      cauchyBeta_ordered_lintegral α s hα hs n,cauchyBetaNormalizer_factorial α s hα hs]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]


end TruthMines.Core.Probability.GaussianSpectral
