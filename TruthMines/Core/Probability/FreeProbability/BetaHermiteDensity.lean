/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.ArrowInterlacing
public import TruthMines.Core.Probability.GammaDirichlet
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Beta-Hermite interlacing density transport

The two changes of variables are the positive arrow coordinates and the
Dixon–Anderson residue coordinates. Their actual Jacobians give the
transition of the Gaussian Vandermonde density at every positive beta.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real Matrix Polynomial
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
namespace TruthMines.Core.Probability.GaussianSpectral

def orderedChamber (n : ℕ) : Set (Fin n→ℝ) := {x | StrictMono x}

theorem measurableSet_orderedChamber (n : ℕ) : MeasurableSet (orderedChamber n) := by
  rw [show orderedChamber n=⋂ i:Fin n,⋂ j:Fin n,{x | i<j→x i<x j} by ext x;simp [orderedChamber,StrictMono]]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i<j
  · simpa [hij] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

def hermiteEnergy {n : ℕ} (x : Fin n→ℝ) : ℝ := ∑ i,(x i)^2

def hermiteWeight {n : ℕ} (α : ℝ) (x : Fin n→ℝ) : ℝ :=
  dixonVandermonde x^(2*α)*Real.exp (-hermiteEnergy x/2)

theorem hermiteWeight_nonneg {n : ℕ} (α : ℝ) (x : Fin n→ℝ) :
    0≤hermiteWeight α x := by
  unfold hermiteWeight dixonVandermonde
  positivity

@[fun_prop]
theorem measurable_hermiteWeight {n : ℕ} (α : ℝ) : Measurable (hermiteWeight (n:=n) α) := by
  unfold hermiteWeight hermiteEnergy dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

/-- The ordered Gaussian Vandermonde normalizer; β=2α. -/
def hermiteOrderedZ (α : ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => hermiteOrderedZ α n*Real.sqrt (2*Real.pi)*
      Real.Gamma (((n+1:ℕ):ℝ)*α)/Real.Gamma α

theorem hermiteOrderedZ_pos (α : ℝ) (hα : 0<α) (n : ℕ) : 0<hermiteOrderedZ α n := by
  induction n with
  | zero=>norm_num [hermiteOrderedZ]
  | succ n ih =>
    unfold hermiteOrderedZ
    exact div_pos (mul_pos (mul_pos ih (by positivity))
      (Real.Gamma_pos_of_pos (mul_pos (by positivity) hα))) (Real.Gamma_pos_of_pos hα)

def orderedHermitePDF {n : ℕ} (α : ℝ) (x : Fin n→ℝ) : ℝ≥0∞ :=
  (orderedChamber n).indicator (fun z=>ENNReal.ofReal (hermiteWeight α z/hermiteOrderedZ α n)) x

@[fun_prop]
theorem measurable_orderedHermitePDF {n : ℕ} (α : ℝ) : Measurable (orderedHermitePDF (n:=n) α) :=
  (ENNReal.measurable_ofReal.comp ((measurable_hermiteWeight α).div_const _)).indicator
    (measurableSet_orderedChamber n)

def orderedHermiteLaw (α : ℝ) (n : ℕ) : Measure (Fin n→ℝ) :=
  volume.withDensity (orderedHermitePDF α)

private theorem dixonRootPoly_coeff_second {n : ℕ} (x : Fin (n+2)→ℝ) :
    (dixonRootPoly x).coeff n=((∑ i,x i)^2-∑ i,(x i)^2)/2 := by
  induction n with
  | zero =>
    change (dixonRootPoly (n:=2) x).coeff 0=((∑ i:Fin 2,x i)^2-∑ i:Fin 2,(x i)^2)/2
    rw [dixonRootPoly,Fin.prod_univ_two,Polynomial.mul_coeff_zero,Fin.sum_univ_two,Fin.sum_univ_two]
    simp
    ring
  | succ n ih =>
    let y : Fin (n+2)→ℝ := fun i=>x i.castSucc
    have hp : dixonRootPoly x=dixonRootPoly y*(X-C (x (Fin.last (n+2)))) := by
      simp [dixonRootPoly,Fin.prod_univ_castSucc,y]
    rw [hp,Polynomial.coeff_mul_X_sub_C,ih y,dixonRootPoly_coeff_prev,
      Fin.sum_univ_castSucc x,Fin.sum_univ_castSucc (fun i=>(x i)^2)]
    change (((∑ i : Fin (n+2),x i.castSucc)^2-∑ i : Fin (n+2),(x i.castSucc)^2)/2)-
      (-(∑ i : Fin (n+2),x i.castSucc))*x (Fin.last (n+2))=_
    ring

theorem arrowEnergy {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (y : Fin (n+2)→ℝ) :
    hermiteEnergy y=hermiteEnergy x+(arrowTrace x y)^2+2*∑ i,arrowCoupling x y i := by
  let v := arrowCoupling x y
  let c := arrowTrace x y
  have h := congrArg (fun p : ℝ[X]=>p.coeff n) (arrowPolynomial_coordinates hx y)
  change (arrowPolynomial x v c).coeff n=(dixonRootPoly y).coeff n at h
  rw [dixonRootPoly_coeff_second,arrowPolynomial,Polynomial.coeff_sub,dixonMixturePoly_coeff] at h
  change hermiteEnergy y=hermiteEnergy x+c^2+2*∑ i,v i
  unfold hermiteEnergy c arrowTrace
  cases n with
  | zero =>
    rw [Polynomial.mul_coeff_zero,Polynomial.coeff_sub,Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero,dixonRootPoly_coeff_prev] at h
    have hsx : (∑ i : Fin 1,(x i)^2)=(∑ i : Fin 1,x i)^2 := by simp [Fin.sum_univ_one]
    dsimp [c,arrowTrace] at h
    nlinarith [hsx]
  | succ n =>
    rw [Polynomial.coeff_X_sub_C_mul,dixonRootPoly_coeff_second,dixonRootPoly_coeff_prev] at h
    dsimp [c,arrowTrace] at h
    nlinarith

private def arrowCrossAbs {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) : ℝ :=
  ∏ i,∏ j,|x i-y j|

private theorem arrowCrossProduct {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    (∏ i,arrowCoupling x y i)=arrowCrossAbs x y/(dixonVandermonde x)^2 := by
  have he (i : Fin (n+1)) : arrowCoupling x y i=(∏ j,|x i-y j|)/|dixonDenom x i| := by
    rw [← abs_of_pos (arrowCoupling_pos hx hy i),arrowCoupling,abs_div,abs_neg,Finset.abs_prod]
  simp_rw [he,Finset.prod_div_distrib,dixonDenom_abs_erase,offdiag_abs_prod]
  rfl

private theorem arrowCouplingPower {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) (α : ℝ) :
    (∏ i,(arrowCoupling x y i)^(α-1))=
      (∏ i,∏ j,|x i-y j|^(α-1))/(dixonVandermonde x)^(2*(α-1)) := by
  have hΔ := dixonVandermonde_pos hx
  have hcross (i : Fin (n+1)) (j : Fin (n+2)) : 0≤|x i-y j| := abs_nonneg _
  rw [Real.finsetProd_rpow _ _ (fun i _=>(arrowCoupling_pos hx hy i).le) _,
    arrowCrossProduct hx hy,Real.div_rpow (by unfold arrowCrossAbs;positivity) (sq_nonneg _),
    ← Real.rpow_natCast,← Real.rpow_mul hΔ.le]
  unfold arrowCrossAbs
  rw [← Real.finsetProd_rpow _ _ (fun i _=>Finset.prod_nonneg (fun j _=>hcross i j)) _]
  simp_rw [← Real.finsetProd_rpow _ _ (fun j _=>hcross _ j) _]
  norm_num

private theorem dixonNormalizer_const {m : ℕ} {y : Fin (m+1)→ℝ} (hy : StrictMono y) (α : ℝ) :
    dixonNodeNormalizer y (fun _=>α)=dixonVandermonde y^(2*α-1) := by
  have hΔ := dixonVandermonde_pos hy
  unfold dixonNodeNormalizer
  change dixonVandermonde y*(∏ i,|dixonDenom y i|^(α-1))=_
  rw [Real.finsetProd_rpow _ _ (fun i _=>abs_nonneg _) _]
  simp_rw [dixonDenom_abs_erase]
  rw [offdiag_abs_prod,← Real.rpow_natCast,← Real.rpow_mul hΔ.le]
  calc
    _=dixonVandermonde y^(1:ℝ)*dixonVandermonde y^(2*(α-1)) := by rw [Real.rpow_one];norm_num
    _=_ := by rw [← Real.rpow_add hΔ];congr 1;ring

/-- Density of independent positive Gamma couplings and a standard
normal corner, in the native finite arrow-coordinate chart. -/
def arrowEntryPDF (α : ℝ) {n : ℕ} (a : Fin (n+2)→ℝ) : ℝ≥0∞ :=
  (∏ i : Fin (n+1),gammaPDFPositive α (a i.castSucc))*gaussianPDF 0 1 (a (Fin.last (n+1)))

@[fun_prop]
theorem measurable_arrowEntryPDF (α : ℝ) (n : ℕ) :
    Measurable (arrowEntryPDF (n:=n) α) := by
  unfold arrowEntryPDF
  exact (measurable_prod _ (fun i _=>(measurable_gammaPDFPositive α).comp (measurable_pi_apply i.castSucc))).mul
    ((measurable_gaussianPDF 0 1).comp (measurable_pi_apply _))

private theorem gaussianPDF_standard (c : ℝ) :
    gaussianPDF 0 1 c=ENNReal.ofReal (Real.exp (-c^2/2)/Real.sqrt (2*Real.pi)) := by
  simp [gaussianPDF,gaussianPDFReal,div_eq_mul_inv,mul_comm]

theorem arrowEntry_lintegral (α : ℝ) (hα : 0<α) (n : ℕ)
    (f : (Fin (n+2)→ℝ)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p : (Fin (n+1)→ℝ)×ℝ,f (Fin.snoc p.1 p.2)
      ∂((Measure.pi fun _ : Fin (n+1)=>gammaMeasure α 1).prod (gaussianReal 0 1)))=
    ∫⁻ a,arrowEntryPDF α a*f a := by
  let g : (Fin (n+1)→ℝ)→ℝ≥0∞ := fun z=>∏ i,gammaPDFPositive α (z i)
  let φ := gaussianPDF 0 1
  let Φ : (Fin (n+1)→ℝ)×ℝ→ℝ≥0∞ := fun p=>f (Fin.snoc p.1 p.2)
  have hg : Measurable g := measurable_prod _ (fun i _=>(measurable_gammaPDFPositive α).comp (measurable_pi_apply i))
  have hφ : Measurable φ := measurable_gaussianPDF 0 1
  have hΦ : Measurable Φ := by
    have he : Φ=(fun p=>f ((simplexSplit (n+1)).symm p)) := by funext p; rw [simplexSplit_symm]
    rw [he]
    exact hf.comp (simplexSplit (n+1)).symm.measurable
  rw [gammaProduct_positiveDensity (fun _ : Fin (n+1)=>α) (fun _=>hα),
    gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0)]
  change (∫⁻ p,Φ p ∂((volume.withDensity g).prod (volume.withDensity φ)))=_
  rw [prod_withDensity hg hφ,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΦ]
  change (∫⁻ p,g p.1*φ p.2*Φ p ∂volume)=_
  rw [← (simplexSplit_preserving (n+1)).lintegral_comp (by fun_prop :
    Measurable (fun p : (Fin (n+1)→ℝ)×ℝ=>g p.1*φ p.2*Φ p))]
  apply lintegral_congr
  intro a
  have he : simplexSplit (n+1) a=((fun i=>a i.castSucc),a (Fin.last (n+1))) := by
    apply Prod.ext
    · ext i
      simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]
      rfl
    · simp [simplexSplit,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.prodComm]
  change g ((simplexSplit (n+1) a).1)*φ ((simplexSplit (n+1) a).2)*Φ (simplexSplit (n+1) a)=_
  have hΦeq : Φ (simplexSplit (n+1) a)=f a := by
    change f (Fin.snoc (simplexSplit (n+1) a).1 (simplexSplit (n+1) a).2)=f a
    rw [← simplexSplit_symm,(simplexSplit (n+1)).symm_apply_apply]
  rw [hΦeq,he]
  rfl

/-- The density after the arrow-coordinate change of variables, expressed
as the joint Dixon–Anderson interlacing density. -/
theorem hermiteArrow_density {n : ℕ} (α : ℝ) (hα : 0<α)
    {x : Fin (n+1)→ℝ} (hx : StrictMono x) {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    orderedHermitePDF α x*ENNReal.ofReal |(arrowDerivative x y).det| * arrowEntryPDF α (arrowCoordinates x y)=
      ENNReal.ofReal
        (dixonVandermonde y*Real.exp (-hermiteEnergy y/2)*
          dixonAndersonWeight y (fun _=>α) x/
          (hermiteOrderedZ α (n+1)*Real.sqrt (2*Real.pi)*(Real.Gamma α)^(n+1))) := by
  classical
  let c := arrowTrace x y
  let v := arrowCoupling x y
  let Δx := dixonVandermonde x
  let Δy := dixonVandermonde y
  let Z := hermiteOrderedZ α (n+1)
  let N := Real.sqrt (2*Real.pi)
  let G := Real.Gamma α
  have hΔx : 0<Δx := dixonVandermonde_pos hx
  have hΔy : 0<Δy := dixonVandermonde_pos (strictMono_arrowChamber hy)
  have hZ : 0<Z := hermiteOrderedZ_pos α hα _
  have hN : 0<N := by unfold N;positivity
  have hG : 0<G := Real.Gamma_pos_of_pos hα
  rw [orderedHermitePDF,Set.indicator_of_mem (show x∈orderedChamber _ from hx),
    arrowJacobian_abs hx hy,arrowEntryPDF]
  simp only [arrowCoordinates,Fin.snoc_castSucc,Fin.snoc_last]
  simp_rw [gammaPDFPositive_of_pos α (arrowCoupling_pos hx hy _),gaussianPDF_standard]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>
      div_nonneg (mul_nonneg (Real.rpow_nonneg (arrowCoupling_pos hx hy i).le _) (Real.exp_nonneg _)) hG.le),
    ← ENNReal.ofReal_mul (div_nonneg (hermiteWeight_nonneg α x) hZ.le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>div_nonneg
       (mul_nonneg (Real.rpow_nonneg (arrowCoupling_pos hx hy i).le _) (Real.exp_nonneg _)) hG.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hermiteWeight_nonneg α x) hZ.le) (div_nonneg hΔy.le hΔx.le))]
  congr 1
  change (hermiteWeight α x/Z)*(Δy/Δx)*
    ((∏ i,v i^(α-1)*Real.exp (-v i)/G)*(Real.exp (-c^2/2)/N))=_
  have hprod : (∏ i,v i^(α-1)*Real.exp (-v i)/G)=
      (∏ i,v i^(α-1))*Real.exp (-∑ i,v i)/G^(n+1) := by
    simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
      Finset.sum_neg_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hprod,show (∏ i,v i^(α-1))=(∏ i,∏ j,|x i-y j|^(α-1))/Δx^(2*(α-1)) from arrowCouplingPower hx hy α]
  have hexp : Real.exp (-hermiteEnergy x/2)*Real.exp (-∑ i,v i)*Real.exp (-c^2/2)=
      Real.exp (-hermiteEnergy y/2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    have he := arrowEnergy hx y
    change hermiteEnergy y=hermiteEnergy x+c^2+2*∑ i,v i at he
    linarith
  have hpow : Δx^(2*α)=Δx^(2*(α-1))*Δx^2 := by
    rw [← Real.rpow_natCast Δx 2,← Real.rpow_add hΔx]
    congr 1
    ring
  have hcross : (∏ i,∏ j,|x i-y j|^(α-1))=∏ j,∏ i,|y j-x i|^(α-1) := by
    rw [Finset.prod_comm]
    simp_rw [abs_sub_comm]
  unfold hermiteWeight dixonAndersonWeight
  change Δx^(2*α)*Real.exp (-hermiteEnergy x/2)/Z*(Δy/Δx)*
    ((∏ i,∏ j,|x i-y j|^(α-1))/Δx^(2*(α-1))*Real.exp (-∑ i,v i)/G^(n+1)*
      (Real.exp (-c^2/2)/N))=
    Δy*Real.exp (-hermiteEnergy y/2)*(Δx*(∏ j,∏ i,|y j-x i|^(α-1)))/(Z*N*G^(n+1))
  rw [hpow,hcross,← hexp]
  field_simp [hZ.ne',hΔx.ne',hN.ne',hG.ne',
    (Real.rpow_pos_of_pos hΔx (2*(α-1))).ne']
  <;> ring

/-- The same joint density under the Dixon–Anderson coordinate change. -/
theorem hermiteDirichlet_density {n : ℕ} (α : ℝ) (hα : 0<α)
    {y : Fin (n+2)→ℝ} (hy : StrictMono y) {x : Fin (n+1)→ℝ}
    (hx : x∈dixonInterlacing y) :
    ENNReal.ofReal
      (dixonVandermonde y*Real.exp (-hermiteEnergy y/2)*
        dixonAndersonWeight y (fun _=>α) x/
        (hermiteOrderedZ α (n+1)*Real.sqrt (2*Real.pi)*(Real.Gamma α)^(n+1)))=
    ENNReal.ofReal |(dixonDerivative y x).det| *
      (orderedHermitePDF α y*dirichletPDF (fun _=>α) (dixonMap y x)) := by
  let Δ := dixonVandermonde y
  let Z := hermiteOrderedZ α (n+1)
  let N := Real.sqrt (2*Real.pi)
  let G := Real.Gamma α
  let Gt := Real.Gamma (((n+2:ℕ):ℝ)*α)
  have hΔ : 0<Δ := dixonVandermonde_pos hy
  have hZ : 0<Z := hermiteOrderedZ_pos α hα _
  have hN : 0<N := by unfold N;positivity
  have hG : 0<G := Real.Gamma_pos_of_pos hα
  have hGt : 0<Gt := Real.Gamma_pos_of_pos (mul_pos (by positivity) hα)
  have hs : dixonMap y x∈openDirichletSimplex (n+1) := dixonMap_mem_simplex hy hx
  have hw : 0≤dirichletWeight (fun _=>α) (dixonMap y x) := by
    unfold dirichletWeight
    exact mul_nonneg (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (hs.1 i).le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rw [orderedHermitePDF,Set.indicator_of_mem (show y∈orderedChamber _ from hy),
    dirichletPDF,Set.indicator_of_mem hs]
  have hγ : (∑ _ : Fin (n+2),α)=((n+2:ℕ):ℝ)*α := by simp [nsmul_eq_mul]
  simp only [hγ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _=ENNReal.ofReal |(dixonDerivative y x).det| *
    (ENNReal.ofReal (hermiteWeight α y/hermiteOrderedZ α (n+2))*
      (ENNReal.ofReal (Gt/G^(n+2))*ENNReal.ofReal (dirichletWeight (fun _=>α) (dixonMap y x))))
  rw [← ENNReal.ofReal_mul (div_nonneg hGt.le (pow_nonneg hG.le _)),
    ← ENNReal.ofReal_mul (div_nonneg (hermiteWeight_nonneg α y) (hermiteOrderedZ_pos α hα _).le),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have htrans := dixonWeight_transport hy hx (fun _=>α)
  rw [dixonNormalizer_const hy α] at htrans
  change |(dixonDerivative y x).det| * dirichletWeight (fun _=>α) (dixonMap y x)=
    dixonAndersonWeight y (fun _=>α) x/Δ^(2*α-1) at htrans
  have hpow : Δ^(2*α)=Δ*Δ^(2*α-1) := by
    calc
      _=Δ^(1:ℝ)*Δ^(2*α-1) := by rw [← Real.rpow_add hΔ];congr 1;ring
      _=_ := by rw [Real.rpow_one]
  change Δ*Real.exp (-hermiteEnergy y/2)*dixonAndersonWeight y (fun _=>α) x/(Z*N*G^(n+1))=
    |(dixonDerivative y x).det| * ((Δ^(2*α)*Real.exp (-hermiteEnergy y/2)/(Z*N*Gt/G))*
      (Gt/G^(n+2)*dirichletWeight (fun _=>α) (dixonMap y x)))
  rw [show |(dixonDerivative y x).det| * ((Δ^(2*α)*Real.exp (-hermiteEnergy y/2)/(Z*N*Gt/G))*
      (Gt/G^(n+2)*dirichletWeight (fun _=>α) (dixonMap y x)))=
    (|(dixonDerivative y x).det| * dirichletWeight (fun _=>α) (dixonMap y x))*
      ((Δ^(2*α)*Real.exp (-hermiteEnergy y/2)/(Z*N*Gt/G))*(Gt/G^(n+2))) by ring,
    htrans,hpow,pow_succ G (n+1)]
  field_simp [hZ.ne',hN.ne',hG.ne',hGt.ne',(Real.rpow_pos_of_pos hΔ (2*α-1)).ne']
  <;> ring

end TruthMines.Core.Probability.GaussianSpectral
