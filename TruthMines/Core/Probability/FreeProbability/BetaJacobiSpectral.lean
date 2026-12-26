/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaJacobiDensity
public import TruthMines.Core.Probability.FreeProbability.BetaLaguerreSpectral
public import TruthMines.Core.Probability.FreeProbability.SelbergIntegral

/-! # Killip–Nenciu's general beta-Jacobi theorem

The canonical-moment tridiagonal matrix law for every positive beta
and both arbitrary positive endpoint parameters is identified with
the exact Selberg eigenvalue density, and its true squared endpoint
eigenvector coordinates have the independent symmetric Dirichlet law.
This is Killip and Nenciu, *Matrix models for circular ensembles*,
Theorem 2, in the affine [0,1] convention. The original [-2,2]
convention is recovered by the actual affine matrix transformation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Real Unitary
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
open TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianSpectral.Laguerre
namespace TruthMines.Core.Probability.GaussianSpectral.Jacobi

private theorem complement_spectral {n : ℕ} {X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hX : X.IsHermitian) :
    1-X=conjStarAlgAut ℝ _ hX.eigenvectorUnitary (Matrix.diagonal (fun i=>1-hX.eigenvalues i)) := by
  let f:=conjStarAlgAut ℝ _ hX.eigenvectorUnitary
  have h := hX.spectral_theorem
  change X=f (Matrix.diagonal (fun i=>hX.eigenvalues i)) at h
  change 1-X=f (Matrix.diagonal (fun i=>1-hX.eigenvalues i))
  calc
    1-X=1-f (Matrix.diagonal (fun i=>hX.eigenvalues i)) := congrArg (fun Y=>1-Y) h
    _=f (1-Matrix.diagonal (fun i=>hX.eigenvalues i)) := by rw [map_sub,map_one]
    _=_ := by
      congr 1
      ext i j : 1
      by_cases hij : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,hij]

theorem hermitian_complement_det {n : ℕ} {X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hX : X.IsHermitian) :
    (1-X).det=∏ i,(1-hX.eigenvalues i) := by
  rw [complement_spectral hX,conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  have hu := congrArg Matrix.det (coe_star_mul_self hX.eigenvectorUnitary)
  rw [Matrix.det_mul,Matrix.det_one] at hu
  calc
    _=((star (↑hX.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)).det*
        (↑hX.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).det)*
        (∏ i,(1-hX.eigenvalues i)) := by ring
    _=_ := by rw [hu,one_mul]

theorem hermitian_interval_iff {n : ℕ} {X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hX : X.IsHermitian) :
    X∈intervalMatrix n ↔ hX.eigenvalues∈selbergCube (n+1) := by
  have hc : (1-X).PosDef ↔ ∀ i,hX.eigenvalues i<1 := by
    rw [complement_spectral hX,conjStarAlgAut_apply,
      Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U:=hX.eigenvectorUnitary)),
      Matrix.posDef_diagonal_iff]
    simp [sub_pos]
  change X.PosDef ∧ (1-X).PosDef ↔ ∀ i,0<hX.eigenvalues i ∧ hX.eigenvalues i<1
  rw [hX.posDef_iff_eigenvalues_pos,hc]
  exact ⟨fun h i=>⟨h.1 i,h.2 i⟩,fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩

def jacobiSpectralTilt {n : ℕ} (α A B : ℝ) (x : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  (selbergCube (n+1)).indicator (fun y=>ENNReal.ofReal
    (normalNormalizer n*offNormalizer n α/canonicalNormalizer n α A B*
      (∏ i,y i)^(A-1)*(∏ i,(1-y i))^(B-1)*Real.exp (hermiteEnergy y/2))) x

theorem measurable_jacobiSpectralTilt {n : ℕ} (α A B : ℝ) :
    Measurable (jacobiSpectralTilt (n:=n) α A B) := by
  unfold jacobiSpectralTilt hermiteEnergy
  apply Measurable.indicator _ (measurableSet_selbergCube _)
  fun_prop

theorem jacobiSpectralTilt_perm {n : ℕ} (α A B : ℝ) (x : Fin (n+1)→ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    jacobiSpectralTilt α A B (x∘σ)=jacobiSpectralTilt α A B x := by
  have hp : (x∘σ)∈selbergCube (n+1) ↔ x∈selbergCube (n+1) := by
    constructor
    · intro hx i
      obtain ⟨j,rfl⟩:=σ.surjective i
      exact hx j
    · intro hx i;exact hx (σ i)
  have hprod : (∏ i,(x∘σ) i)=∏ i,x i := Equiv.prod_comp σ x
  have hprod' : (∏ i,(1-(x∘σ) i))=∏ i,(1-x i) := Equiv.prod_comp σ (fun i=>1-x i)
  have hE : hermiteEnergy (x∘σ)=hermiteEnergy x := Equiv.sum_comp σ (fun i=>(x i)^2)
  by_cases hx : x∈selbergCube (n+1)
  · rw [jacobiSpectralTilt,jacobiSpectralTilt,Set.indicator_of_mem (hp.mpr hx),Set.indicator_of_mem hx,hprod,hprod',hE]
  · rw [jacobiSpectralTilt,jacobiSpectralTilt,Set.indicator_of_notMem (fun h=>hx (hp.mp h)),Set.indicator_of_notMem hx]

theorem jacobiTilt_ae_spectral {n : ℕ} {α A B : ℝ} (hα : 0<α) :
    jacobiTilt (n:=n) α A B=ᵐ[betaHermiteMatrixLaw α n]
      fun X=>jacobiSpectralTilt α A B (betaHermiteSpectralCoordinates X).1 := by
  filter_upwards [betaHermiteSpectralCoordinates_ae_actual α hα n] with X h
  obtain ⟨hX,hx,hu,hr,hi,hw⟩:=h
  let x := (betaHermiteSpectralCoordinates X).1
  obtain ⟨σ,hσ⟩:=sameRange_perm hi hx.injective hr
  have hdet : X.det=∏ i,x i := by
    rw [hX.det_eq_prod_eigenvalues,hσ]
    exact Equiv.prod_comp σ x
  have hdet' : (1-X).det=∏ i,(1-x i) := by
    rw [hermitian_complement_det hX,hσ]
    exact Equiv.prod_comp σ (fun i=>1-x i)
  have htr2 : (X^2).trace=hermiteEnergy x := by
    rw [trace_square_eigenvalues hX,hσ]
    exact Equiv.sum_comp σ (fun i=>(x i)^2)
  have hp : X∈intervalMatrix n ↔ x∈selbergCube (n+1) := by
    rw [hermitian_interval_iff hX,hσ]
    constructor
    · intro h i
      obtain ⟨j,rfl⟩:=σ.surjective i
      exact h j
    · intro h i;exact h (σ i)
  change jacobiTilt α A B X=jacobiSpectralTilt α A B x
  by_cases hxpos : x∈selbergCube (n+1)
  · rw [jacobiTilt,jacobiSpectralTilt,Set.indicator_of_mem hxpos,Set.indicator_of_mem (hp.mpr hxpos),
      hdet,hdet',htr2]
  · rw [jacobiTilt,jacobiSpectralTilt,Set.indicator_of_notMem hxpos,
      Set.indicator_of_notMem (fun h=>hxpos (hp.mp h))]

/-- Selberg density, extended by zero off the positive unit cube. -/
def jacobiCubeWeight {n : ℕ} (α A B : ℝ) (x : Fin (n+1)→ℝ) : ℝ :=
  (selbergCube (n+1)).indicator (selbergWeight A B α) x

theorem measurable_jacobiCubeWeight {n : ℕ} (α A B : ℝ) :
    Measurable (jacobiCubeWeight (n:=n) α A B) :=
  (measurable_selbergWeight A B α).indicator (measurableSet_selbergCube _)

theorem jacobi_weighted_hermite_density {n : ℕ} {α A B Z : ℝ}
    (hα : 0<α) (hA : 0<A) (hB : 0<B) (hZ : 0<Z) (x : Fin (n+1)→ℝ) :
    ENNReal.ofReal (hermiteWeight α x/Z)*jacobiSpectralTilt α A B x=
      ENNReal.ofReal (jacobiCubeWeight α A B x/
        (Z*canonicalNormalizer n α A B/(normalNormalizer n*offNormalizer n α))) := by
  by_cases hx : x∈selbergCube (n+1)
  · rw [jacobiSpectralTilt,jacobiCubeWeight,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      ← ENNReal.ofReal_mul (div_nonneg (hermiteWeight_nonneg _ _) hZ.le)]
    congr 1
    unfold hermiteWeight selbergWeight selbergBoundaryWeight
    rw [← Real.finsetProd_rpow _ _ (fun i _=>(hx i).1.le),
      ← Real.finsetProd_rpow _ _ (fun i _=>sub_nonneg.mpr (hx i).2.le),Finset.prod_mul_distrib]
    have he : Real.exp (-hermiteEnergy x/2)*Real.exp (hermiteEnergy x/2)=1 := by
      rw [← Real.exp_add,show -hermiteEnergy x/2+hermiteEnergy x/2=0 by ring,Real.exp_zero]
    let P := dixonVandermonde x^(2*α)*(∏ i,x i^(A-1))*(∏ i,(1-x i)^(B-1))
    calc
      _=P*(Real.exp (-hermiteEnergy x/2)*Real.exp (hermiteEnergy x/2))/
          (Z*canonicalNormalizer n α A B/(normalNormalizer n*offNormalizer n α)) := by
        unfold P
        field_simp [hZ.ne',(canonicalNormalizer_pos hα hA hB).ne',
          (normalNormalizer_pos n).ne',(offNormalizer_pos hα).ne']
        <;> ring
      _=_ := by rw [he,mul_one];unfold P;ring
  · simp [jacobiSpectralTilt,jacobiCubeWeight,hx]

def canonicalSpectralNormalizer (n : ℕ) (α A B : ℝ) : ℝ :=
  hermiteOrderedZ α (n+1)*canonicalNormalizer n α A B/(normalNormalizer n*offNormalizer n α)

theorem canonicalSpectralNormalizer_pos {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    0<canonicalSpectralNormalizer n α A B :=
  div_pos (mul_pos (hermiteOrderedZ_pos α hα _) (canonicalNormalizer_pos hα hA hB))
    (mul_pos (normalNormalizer_pos n) (offNormalizer_pos hα))

def orderedBetaJacobiPDF {n : ℕ} (α A B : ℝ) (x : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  (selbergOrderedCube (n+1)).indicator
    (fun z=>ENNReal.ofReal (selbergWeight A B α z/canonicalSpectralNormalizer n α A B)) x

theorem measurable_orderedBetaJacobiPDF {n : ℕ} (α A B : ℝ) : Measurable (orderedBetaJacobiPDF (n:=n) α A B) :=
  (ENNReal.measurable_ofReal.comp ((measurable_selbergWeight A B α).div_const _)).indicator
    (measurableSet_selbergOrderedCube _)

def orderedBetaJacobiLaw (α A B : ℝ) (n : ℕ) : Measure (Fin (n+1)→ℝ) :=
  volume.withDensity (orderedBetaJacobiPDF α A B)

theorem orderedBetaJacobiLaw_tilt {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    orderedBetaJacobiLaw α A B n=(orderedHermiteLaw α (n+1)).withDensity (jacobiSpectralTilt α A B) := by
  rw [orderedBetaJacobiLaw,orderedHermiteLaw,← withDensity_mul _ (measurable_orderedHermitePDF α)
    (measurable_jacobiSpectralTilt α A B)]
  congr 1
  funext x
  change orderedBetaJacobiPDF α A B x=orderedHermitePDF α x*jacobiSpectralTilt α A B x
  by_cases hx : x∈orderedChamber (n+1)
  · rw [orderedHermitePDF,Set.indicator_of_mem hx,jacobi_weighted_hermite_density hα hA hB
      (hermiteOrderedZ_pos α hα _)]
    by_cases hy : x∈selbergCube (n+1)
    · have hxy : x∈selbergOrderedCube (n+1):=⟨hx,hy⟩
      rw [orderedBetaJacobiPDF,Set.indicator_of_mem hxy,jacobiCubeWeight,Set.indicator_of_mem hy,canonicalSpectralNormalizer]
    · have hxy : x∉selbergOrderedCube (n+1):=fun h=>hy h.2
      simp [orderedBetaJacobiPDF,hxy,jacobiCubeWeight,hy]
  · have hxy : x∉selbergOrderedCube (n+1):=fun h=>hx h.1
    simp [orderedBetaJacobiPDF,orderedHermitePDF,hx,hxy]

/-- Killip–Nenciu Theorem 2, joint eigenvalue and independent endpoint
weight law for every positive beta and both positive endpoint shapes. -/
theorem betaJacobiSpectral_law {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    Measure.map betaHermiteSpectralCoordinates (betaJacobiMatrixLaw α A B n)=
      (orderedBetaJacobiLaw α A B n).prod (dirichletLaw (fun _ : Fin (n+1)=>α)) := by
  let S:=betaHermiteSpectralCoordinates (n:=n)
  let H:=betaHermiteMatrixLaw α n
  let L:=orderedHermiteLaw α (n+1)
  let Q:=dirichletLaw (fun _ : Fin (n+1)=>α)
  haveI : IsProbabilityMeasure L:=orderedHermiteLaw_probability α hα n
  haveI : IsProbabilityMeasure Q:=dirichletLaw_probability _ (fun _=>hα)
  rw [betaJacobiMatrixLaw_tilt hα hA hB,orderedBetaJacobiLaw_tilt hα hA hB]
  change Measure.map S (H.withDensity (jacobiTilt α A B))=(L.withDensity (jacobiSpectralTilt α A B)).prod Q
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_betaHermiteSpectralCoordinates n)]
  have h1 : Measurable (fun X=>f (S X)):=hf.comp (measurable_betaHermiteSpectralCoordinates n)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_jacobiTilt α A B) h1]
  have he : (∫⁻ X,jacobiTilt α A B X*f (S X) ∂H)=
      ∫⁻ X,jacobiSpectralTilt α A B (S X).1*f (S X) ∂H := by
    apply lintegral_congr_ae
    filter_upwards [jacobiTilt_ae_spectral (A:=A) (B:=B) hα] with X h
    exact congrArg (fun t=>t*f (S X)) h
  change (∫⁻ X,jacobiTilt α A B X*f (S X) ∂H)=_
  rw [he]
  have h2 : Measurable (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>jacobiSpectralTilt α A B p.1*f p) :=
    ((measurable_jacobiSpectralTilt α A B).comp measurable_fst).mul hf
  change (∫⁻ X,(fun p=>jacobiSpectralTilt α A B p.1*f p) (S X) ∂H)=_
  rw [← lintegral_map h2 (measurable_betaHermiteSpectralCoordinates n)]
  change (∫⁻ p,jacobiSpectralTilt α A B p.1*f p ∂Measure.map S H)=_
  rw [show Measure.map S H=L.prod Q from betaHermiteSpectralCoordinates_law α hα n,
    prod_withDensity_left (measurable_jacobiSpectralTilt α A B)]
  have h3 : Measurable (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>jacobiSpectralTilt α A B p.1) :=
    (measurable_jacobiSpectralTilt α A B).comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ h3 hf]
  rfl

theorem betaJacobiFullSpectral_law {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    Measure.map (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>
      ((betaHermiteSpectralCoordinates X).1,fullDirichletCoordinates (betaHermiteSpectralCoordinates X).2))
      (betaJacobiMatrixLaw α A B n)=
      (orderedBetaJacobiLaw α A B n).prod
        (Measure.map fullDirichletCoordinates (dirichletLaw (fun _ : Fin (n+1)=>α))) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have hm : Measurable (Prod.map (id : (Fin (n+1)→ℝ)→(Fin (n+1)→ℝ)) (fullDirichletCoordinates (n:=n))) :=
    measurable_id.prodMap (continuous_fullDirichletCoordinates n).measurable
  change Measure.map (Prod.map id fullDirichletCoordinates ∘ betaHermiteSpectralCoordinates) _=_
  rw [← Measure.map_map hm (measurable_betaHermiteSpectralCoordinates n),betaJacobiSpectral_law hα hA hB,
    ← Measure.map_prod_map _ _ measurable_id (continuous_fullDirichletCoordinates n).measurable,
    Measure.map_id]

theorem betaJacobiSpectral_ae_actual {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    ∀ᵐ X ∂betaJacobiMatrixLaw α A B n,
      ∃ hX : X.IsHermitian,
        let p:=betaHermiteSpectralCoordinates X
        X∈intervalMatrix n ∧ StrictMono p.1 ∧ (∀ i,p.1 i∈Set.Ioo 0 1) ∧ p.2∈openDirichletSimplex n ∧
          Set.range hX.eigenvalues=Set.range p.1 ∧ Function.Injective hX.eigenvalues ∧
          ∀ i j : Fin (n+1),hX.eigenvalues i=p.1 j →
            fullDirichletCoordinates p.2 j=
              ((hX.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 i)^2 := by
  rw [betaJacobiMatrixLaw_tilt hα hA hB]
  have hactual := (withDensity_absolutelyContinuous (betaHermiteMatrixLaw α n) (jacobiTilt α A B)).ae_le
    (betaHermiteSpectralCoordinates_ae_actual α hα n)
  have hp : ∀ᵐ X ∂(betaHermiteMatrixLaw α n).withDensity (jacobiTilt α A B),X∈intervalMatrix n := by
    rw [ae_withDensity_iff (measurable_jacobiTilt α A B)]
    exact Filter.Eventually.of_forall fun X h=>by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
  filter_upwards [hactual,hp] with X h hpd
  obtain ⟨hX,hx,hu,hr,hi,hw⟩:=h
  refine ⟨hX,hpd,hx,?_,hu,hr,hi,hw⟩
  intro i
  obtain ⟨j,hj⟩ : (betaHermiteSpectralCoordinates X).1 i∈Set.range hX.eigenvalues := by
    rw [hr];exact ⟨i,rfl⟩
  rw [← hj]
  exact (hermitian_interval_iff hX).mp hpd j

theorem orderedBetaJacobiLaw_probability {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    IsProbabilityMeasure (orderedBetaJacobiLaw α A B n) := by
  haveI := betaJacobiMatrixLaw_probability (n:=n) hα hA hB
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have h := congrArg (fun μ : Measure ((Fin (n+1)→ℝ)×(Fin n→ℝ))=>μ Set.univ)
    (betaJacobiSpectral_law (n:=n) hα hA hB)
  rw [Measure.map_apply (measurable_betaHermiteSpectralCoordinates n) MeasurableSet.univ,
    Set.preimage_univ,measure_univ (μ:=betaJacobiMatrixLaw α A B n),← Set.univ_prod_univ,Measure.prod_prod,
    measure_univ (μ:=dirichletLaw (fun _ : Fin (n+1)=>α)),mul_one] at h
  exact ⟨h.symm⟩

theorem canonicalSpectralNormalizer_eq_selberg {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    canonicalSpectralNormalizer n α A B=selbergOrderedNormalizer (n+1) A B α := by
  haveI := orderedBetaJacobiLaw_probability (n:=n) hα hA hB
  let Z:=canonicalSpectralNormalizer n α A B
  have hZ : 0<Z:=canonicalSpectralNormalizer_pos hα hA hB
  have hS := selbergOrderedNormalizer_pos (n+1) A B α hA hB hα
  have h : orderedBetaJacobiLaw α A B n Set.univ=1:=measure_univ
  rw [orderedBetaJacobiLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  change (∫⁻ x,(selbergOrderedCube (n+1)).indicator (fun y=>ENNReal.ofReal (selbergWeight A B α y/Z)) x)=1 at h
  rw [lintegral_indicator (measurableSet_selbergOrderedCube _)] at h
  change (∫⁻ x in selbergOrderedCube (n+1),ENNReal.ofReal (selbergWeight A B α x/Z))=1 at h
  have he (x : Fin (n+1)→ℝ) : ENNReal.ofReal (selbergWeight A B α x/Z)=
      ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (selbergWeight A B α x) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    congr 1;ring
  simp_rw [he] at h
  have hm : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (selbergWeight A B α x)) :=
    ENNReal.measurable_ofReal.comp (measurable_selbergWeight A B α)
  rw [lintegral_const_mul'' _ hm.aemeasurable,selbergOrdered_lintegral (n+1) A B α hA hB hα] at h
  have hmul : ENNReal.ofReal Z*ENNReal.ofReal Z⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hZ.le,mul_inv_cancel₀ hZ.ne',ENNReal.ofReal_one]
  apply (ENNReal.ofReal_eq_ofReal_iff hZ.le hS.le).mp
  change ENNReal.ofReal Z=_
  calc
    _=ENNReal.ofReal Z*(ENNReal.ofReal Z⁻¹*ENNReal.ofReal (selbergOrderedNormalizer (n+1) A B α)) := by rw [h,mul_one]
    _=_ := by rw [← mul_assoc,hmul,one_mul]

/-- The exact ordered Selberg density with its canonical Gamma-product constant. -/
theorem orderedBetaJacobiLaw_selberg {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    orderedBetaJacobiLaw α A B n=volume.withDensity
      ((selbergOrderedCube (n+1)).indicator
        (fun x=>ENNReal.ofReal (selbergWeight A B α x/selbergOrderedNormalizer (n+1) A B α))) := by
  rw [orderedBetaJacobiLaw]
  congr 1
  funext x
  rw [orderedBetaJacobiPDF,canonicalSpectralNormalizer_eq_selberg hα hA hB]

/-- The full unordered Jacobi ensemble, for every nonnegative
measurable symmetric observable, with the Selberg Gamma product. -/
theorem betaJacobi_unordered_symmetric {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B)
    (f : (Fin (n+1)→ℝ)→ℝ≥0∞) (hf : Measurable f)
    (hperm : ∀ x (σ : Equiv.Perm (Fin (n+1))),f (x∘σ)=f x) :
    (∫⁻ x,f x ∂orderedBetaJacobiLaw α A B n)=
      ∫⁻ x,f x ∂volume.withDensity (fun z=>ENNReal.ofReal (jacobiCubeWeight α A B z/
        selbergGammaProduct (n+1) A B α)) := by
  rw [orderedBetaJacobiLaw_tilt hα hA hB,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_jacobiSpectralTilt α A B) hf]
  have hm : Measurable (fun x=>jacobiSpectralTilt α A B x*f x):=(measurable_jacobiSpectralTilt α A B).mul hf
  have hs := hermite_unordered_symmetric α hα (n+1) (fun x=>jacobiSpectralTilt α A B x*f x) hm
    (fun x σ=>by rw [jacobiSpectralTilt_perm,hperm])
  change (∫⁻ x,jacobiSpectralTilt α A B x*f x ∂orderedHermiteLaw α (n+1))=_
  have hMeas : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (jacobiCubeWeight α A B x/
      selbergGammaProduct (n+1) A B α)) :=
    ENNReal.measurable_ofReal.comp ((measurable_jacobiCubeWeight α A B).div_const _)
  rw [hs,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hMeas hf]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (hermiteWeight α x/mehtaGammaProduct α (n+1))*(jacobiSpectralTilt α A B x*f x)=_
  have hM : 0<mehtaGammaProduct α (n+1) := by
    rw [mehtaGammaProduct_factorial_ordered α hα]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hermiteOrderedZ_pos α hα _)
  have hN : mehtaGammaProduct α (n+1)*canonicalNormalizer n α A B/(normalNormalizer n*offNormalizer n α)=
      selbergGammaProduct (n+1) A B α := by
    rw [mehtaGammaProduct_factorial_ordered α hα,selbergGammaProduct_factorial_ordered _ _ _ _ hA hB hα,
      ← canonicalSpectralNormalizer_eq_selberg hα hA hB,canonicalSpectralNormalizer]
    ring
  rw [← mul_assoc,jacobi_weighted_hermite_density hα hA hB hM,hN]
  rfl


/-- Geronimus's coefficients in the original real Verblunsky
convention, α_{-1} = -1 and α_{2k} = 2o_k - 1,
α_{2k+1} = 2e_k - 1. -/
def geronimusDiagonal {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin (n+1)→ℝ :=
  fun i=>(1-(2*previousEven e i-1))*(2*o i-1)-
    (1+(2*previousEven e i-1))*Fin.cases (-1) (fun j=>2*o j.castSucc-1) i

def geronimusSquare {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>(1-(2*previousEven e i.castSucc-1))*(1-(2*o i.castSucc-1)^2)*(1+(2*e i-1))

theorem geronimusDiagonal_affine {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) :
    geronimusDiagonal o e=fun i=>4*lagDiag (canonicalT o e) (canonicalS o e) i-2 := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;>
    simp [geronimusDiagonal,previousEven,lagDiag,canonicalT,canonicalS] <;> ring

theorem geronimusSquare_affine {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) :
    geronimusSquare o e=fun i=>16*lagOff (canonicalT o e) (canonicalS o e) i := by
  funext i
  simp [geronimusSquare,lagOff,canonicalT,canonicalS]
  ring

theorem nativeJacobi_affine {n : ℕ} (d : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    (4:ℝ) • betaHermiteMatrix n d r-(2:ℝ) • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=
      betaHermiteMatrix n (fun i=>4*d i-2) (fun i=>16*r i) := by
  induction n with
  | zero =>
    ext i j : 1
    have hi : i=0:=Fin.eq_zero i
    have hj : j=0:=Fin.eq_zero j
    subst i;subst j
    simp [betaHermiteMatrix,hermiteSingleton]
  | succ n ih =>
    have hscale : Real.sqrt (16*r 0)=4*Real.sqrt (r 0) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤16),show Real.sqrt 16=4 by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq_eq_abs];norm_num]
    ext i j : 1
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp [betaHermiteMatrix,jacobiBorder]
      · simp only [betaHermiteMatrix,jacobiBorder,Fin.cases_zero,Fin.cases_succ,
          Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _),ite_false,
          mul_zero,sub_zero,hscale]
        by_cases h : l.val=0 <;> simp [h]
    · refine Fin.cases ?_ (fun l=>?_) j
      · simp only [betaHermiteMatrix,jacobiBorder,Fin.cases_succ,Fin.cases_zero,
          Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fin.succ_ne_zero,ite_false,
          mul_zero,sub_zero,hscale]
        by_cases h : k.val=0 <;> simp [h]
      · have he:=congrFun (congrFun (ih (d∘Fin.succ) (r∘Fin.succ)) k) l
        simp only [betaHermiteMatrix,jacobiBorder,Fin.cases_succ,Matrix.sub_apply,Matrix.smul_apply,
          smul_eq_mul,Matrix.one_apply,Fin.succ_inj]
        exact he

/-- The affine matrix used by Killip–Nenciu, with the actual
Geronimus tridiagonal entries (diagonal b and squared off-diagonal a²). -/
theorem geronimus_native_matrix {n : ℕ} (o : Fin (n+1)→ℝ) (e : Fin n→ℝ) :
    (4:ℝ) • betaHermiteMatrix n (lagDiag (canonicalT o e) (canonicalS o e)) (lagOff (canonicalT o e) (canonicalS o e))-
        (2:ℝ) • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=
      betaHermiteMatrix n (geronimusDiagonal o e) (geronimusSquare o e) := by
  rw [nativeJacobi_affine,geronimusDiagonal_affine,geronimusSquare_affine]

def originalJacobiAffine {n : ℕ} (X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (4:ℝ) • X-(2:ℝ) • 1

/-- The very same unitary eigenbasis diagonalizes the affine source
matrix, with the true eigenvalues dilated to (-2,2). -/
theorem originalJacobiAffine_spectral {n : ℕ} {X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hX : X.IsHermitian) :
    originalJacobiAffine X=conjStarAlgAut ℝ _ hX.eigenvectorUnitary
      (Matrix.diagonal (fun i=>4*hX.eigenvalues i-2)) := by
  let f:=conjStarAlgAut ℝ _ hX.eigenvectorUnitary
  have h:=hX.spectral_theorem
  change X=f (Matrix.diagonal (fun i=>hX.eigenvalues i)) at h
  change (4:ℝ) • X-(2:ℝ) • 1=f (Matrix.diagonal (fun i=>4*hX.eigenvalues i-2))
  calc
    (4:ℝ) • X-(2:ℝ) • 1=(4:ℝ) • f (Matrix.diagonal (fun i=>hX.eigenvalues i))-(2:ℝ) • 1 :=
      congrArg (fun Y=>(4:ℝ) • Y-(2:ℝ) • 1) h
    _=f ((4:ℝ) • Matrix.diagonal (fun i=>hX.eigenvalues i)-(2:ℝ) • 1) := by rw [map_sub,map_smul,map_smul,map_one]
    _=_ := by
      congr 1
      ext i j : 1
      by_cases hij : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,hij,smul_eq_mul]


def killipNenciuMatrixLaw (α A B : ℝ) (n : ℕ) :
    Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  Measure.map originalJacobiAffine (betaJacobiMatrixLaw α A B n)

theorem killipNenciuMatrixLaw_entries (α A B : ℝ) (n : ℕ) :
    killipNenciuMatrixLaw α A B n=
      Measure.map (fun z : Coord n→ℝ=>betaHermiteMatrix n (geronimusDiagonal (tCoord z) (sCoord z))
        (geronimusSquare (tCoord z) (sCoord z))) (canonicalEntryLaw n α A B) := by
  rw [killipNenciuMatrixLaw,betaJacobiMatrixLaw,Measure.map_map
    (by unfold originalJacobiAffine;fun_prop : Measurable (originalJacobiAffine (n:=n)))
    ((continuous_jacobiMap n).comp (continuous_canonicalChart n)).measurable]
  congr 1
  funext z
  change (4:ℝ) • jacobiMap (canonicalChart z)-(2:ℝ) • 1=_
  rw [jacobiMap,canonicalChart_t,canonicalChart_s,geronimus_native_matrix]

def killipNenciuSpectralCoordinates {n : ℕ} (X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (Fin (n+1)→ℝ)×(Fin n→ℝ) :=
  let p:=betaHermiteSpectralCoordinates ((1/4:ℝ) • (X+(2:ℝ) • 1))
  (fun i=>4*p.1 i-2,p.2)

theorem measurable_killipNenciuSpectralCoordinates (n : ℕ) :
    Measurable (killipNenciuSpectralCoordinates (n:=n)) := by
  unfold killipNenciuSpectralCoordinates
  have h : Measurable (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>
      betaHermiteSpectralCoordinates ((1/4:ℝ) • (X+(2:ℝ) • 1))) :=
    (measurable_betaHermiteSpectralCoordinates n).comp (by fun_prop)
  have h1 : Measurable (fun x : Fin (n+1)→ℝ=>fun i=>4*x i-2) := by fun_prop
  exact (h1.comp h.fst).prodMk h.snd

/-- Exact original-scale law (on (-2,2)), with the independent
endpoint Dirichlet coordinates unaffected by the affine dilation.
The original paper's exponents a,b correspond to A=b+1, B=a+1. -/
theorem killipNenciuSpectral_law {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    Measure.map killipNenciuSpectralCoordinates (killipNenciuMatrixLaw α A B n)=
      (Measure.map (fun x : Fin (n+1)→ℝ=>fun i=>4*x i-2) (orderedBetaJacobiLaw α A B n)).prod
        (dirichletLaw (fun _ : Fin (n+1)=>α)) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have hm : Measurable (fun x : Fin (n+1)→ℝ=>fun i=>4*x i-2) := by fun_prop
  rw [killipNenciuMatrixLaw,Measure.map_map (measurable_killipNenciuSpectralCoordinates n)
    (by unfold originalJacobiAffine;fun_prop : Measurable (originalJacobiAffine (n:=n)))]
  have he : (killipNenciuSpectralCoordinates ∘ originalJacobiAffine (n:=n))=
      (Prod.map (fun x : Fin (n+1)→ℝ=>fun i=>4*x i-2) (id : (Fin n→ℝ)→(Fin n→ℝ)))∘betaHermiteSpectralCoordinates := by
    funext X
    have hcancel : (1/4:ℝ) • (originalJacobiAffine X +(2:ℝ) • 1)=X := by
      rw [originalJacobiAffine,sub_add_cancel,smul_smul]
      norm_num
    change killipNenciuSpectralCoordinates (originalJacobiAffine X)=_
    unfold killipNenciuSpectralCoordinates
    rw [hcancel]
    rfl
  rw [he,← Measure.map_map (hm.prodMap measurable_id) (measurable_betaHermiteSpectralCoordinates n),
    betaJacobiSpectral_law hα hA hB,← Measure.map_prod_map _ _ hm measurable_id,Measure.map_id]

end TruthMines.Core.Probability.GaussianSpectral.Jacobi
