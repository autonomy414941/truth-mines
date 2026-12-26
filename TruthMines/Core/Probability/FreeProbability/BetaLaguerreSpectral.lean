/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaLaguerreDensity
public import TruthMines.Core.Probability.FreeProbability.BetaHermiteSpectral

/-! # Dumitriu–Edelman's beta-Laguerre theorem

The positive Cholesky transport changes the beta-Hermite matrix density
by a spectral tilt alone. The genuine native ordered eigenvalues now
have the Laguerre Vandermonde density with the exact Gamma-product
normalizer, while the squared endpoint eigenvector coordinates retain
their independent Dirichlet law. This is Theorem 3.4 of Dumitriu and
Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
in the unit-rate Gamma convention (the chi model divided by sqrt(2)).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Real Unitary
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
namespace TruthMines.Core.Probability.GaussianSpectral.Laguerre

def positiveSpectrum (n : ℕ) : Set (Fin n→ℝ) := {x | ∀ i,0<x i}

theorem measurableSet_positiveSpectrum (n : ℕ) : MeasurableSet (positiveSpectrum n) := by
  rw [show positiveSpectrum n=⋂ i : Fin n,{x | 0<x i} by ext x;simp [positiveSpectrum]]
  exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i)

def spectralTilt {n : ℕ} (α a : ℝ) (x : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  (positiveSpectrum (n+1)).indicator
    (fun y=>ENNReal.ofReal (normalNormalizer n/diagNormalizer n α a*
      (∏ i,y i)^(laguerrePower n α a)*Real.exp (-(∑ i,y i)+hermiteEnergy y/2))) x

theorem measurable_spectralTilt {n : ℕ} (α a : ℝ) :
    Measurable (spectralTilt (n:=n) α a) := by
  unfold spectralTilt hermiteEnergy
  apply Measurable.indicator _ (measurableSet_positiveSpectrum _)
  fun_prop

theorem spectralTilt_perm {n : ℕ} (α a : ℝ) (x : Fin (n+1)→ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    spectralTilt α a (x∘σ)=spectralTilt α a x := by
  have hp : (x∘σ)∈positiveSpectrum (n+1) ↔ x∈positiveSpectrum (n+1) := by
    constructor
    · intro hx i
      obtain ⟨j,rfl⟩:=σ.surjective i
      exact hx j
    · intro hx i;exact hx (σ i)
  have hsum : (∑ i,(x∘σ) i)=∑ i,x i := Equiv.sum_comp σ x
  have hprod : (∏ i,(x∘σ) i)=∏ i,x i := Equiv.prod_comp σ x
  have hE : hermiteEnergy (x∘σ)=hermiteEnergy x := Equiv.sum_comp σ (fun i=>(x i)^2)
  by_cases hx : x∈positiveSpectrum (n+1)
  · rw [spectralTilt,spectralTilt,Set.indicator_of_mem (hp.mpr hx),Set.indicator_of_mem hx,hsum,hprod,hE]
  · rw [spectralTilt,spectralTilt,Set.indicator_of_notMem (fun h=>hx (hp.mp h)),Set.indicator_of_notMem hx]

private theorem trace_square_eigenvalues {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : A.IsHermitian) :
    (A^2).trace=∑ i,(hA.eigenvalues i)^2 := by
  have he := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>B^2) hA.spectral_theorem
  change A^2=(conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ hA.eigenvalues)))^2 at he
  rw [← map_pow,diagonal_pow] at he
  rw [he,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul,trace_diagonal]
  rfl

private theorem sameRange_perm {I X : Type*} {f g : I→X} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Set.range f=Set.range g) :
    ∃ σ : Equiv.Perm I,f=g∘σ := by
  let e : Set.range f ≃ Set.range g := Equiv.subtypeEquivRight (fun x=>by rw [h])
  let σ := (Equiv.ofInjective f hf).trans (e.trans (Equiv.ofInjective g hg).symm)
  refine ⟨σ,?_⟩
  funext i
  change f i=g ((Equiv.ofInjective g hg).symm (e ((Equiv.ofInjective f hf) i)))
  exact (Equiv.apply_ofInjective_symm hg (e ((Equiv.ofInjective f hf) i))).symm

theorem matrixTilt_ae_spectral {n : ℕ} {α a : ℝ} (hα : 0<α) :
    matrixTilt (n:=n) α a=ᵐ[betaHermiteMatrixLaw α n]
      fun A=>spectralTilt α a (betaHermiteSpectralCoordinates A).1 := by
  filter_upwards [betaHermiteSpectralCoordinates_ae_actual α hα n] with A h
  obtain ⟨hA,hx,hu,hr,hi,hw⟩:=h
  let x := (betaHermiteSpectralCoordinates A).1
  obtain ⟨σ,hσ⟩:=sameRange_perm hi hx.injective hr
  have hdet : A.det=∏ i,x i := by
    rw [hA.det_eq_prod_eigenvalues,hσ]
    exact Equiv.prod_comp σ x
  have htr : A.trace=∑ i,x i := by
    rw [hA.trace_eq_sum_eigenvalues,hσ]
    exact Equiv.sum_comp σ x
  have htr2 : (A^2).trace=hermiteEnergy x := by
    rw [trace_square_eigenvalues hA,hσ]
    exact Equiv.sum_comp σ (fun i=>(x i)^2)
  have hp : A.PosDef ↔ x∈positiveSpectrum (n+1) := by
    rw [hA.posDef_iff_eigenvalues_pos,hσ]
    constructor
    · intro h i;obtain ⟨j,rfl⟩:=σ.surjective i;exact h j
    · intro h i;exact h (σ i)
  change matrixTilt α a A=spectralTilt α a x
  by_cases hxpos : x∈positiveSpectrum (n+1)
  · rw [matrixTilt,spectralTilt,Set.indicator_of_mem hxpos,
      Set.indicator_of_mem (show A∈{B | B.PosDef} from hp.mpr hxpos),hdet,htr,htr2]
  · rw [matrixTilt,spectralTilt,Set.indicator_of_notMem hxpos,
      Set.indicator_of_notMem (show A∉{B | B.PosDef} from fun h=>hxpos (hp.mp h))]

/-- The Laguerre Vandermonde weight on the real positive orthant. -/
def laguerreWeight {n : ℕ} (α a : ℝ) (x : Fin (n+1)→ℝ) : ℝ :=
  (positiveSpectrum (n+1)).indicator
    (fun y=>dixonVandermonde y^(2*α)*(∏ i,y i)^(laguerrePower n α a)*Real.exp (-(∑ i,y i))) x

theorem measurable_laguerreWeight {n : ℕ} (α a : ℝ) :
    Measurable (laguerreWeight (n:=n) α a) := by
  unfold laguerreWeight dixonVandermonde
  apply Measurable.indicator _ (measurableSet_positiveSpectrum _)
  simp only [Matrix.det_vandermonde]
  fun_prop

theorem laguerreWeight_nonneg {n : ℕ} (α a : ℝ) (x : Fin (n+1)→ℝ) :
    0≤laguerreWeight α a x := by
  unfold laguerreWeight
  apply Set.indicator_nonneg
  intro y hy
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _=>(hy i).le) _)) (Real.exp_pos _).le

def laguerreOrderedZ (n : ℕ) (α a : ℝ) : ℝ :=
  hermiteOrderedZ α (n+1)*diagNormalizer n α a/normalNormalizer n

theorem laguerreOrderedZ_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    0<laguerreOrderedZ n α a :=
  div_pos (mul_pos (hermiteOrderedZ_pos α hα _) (diagNormalizer_pos hα ha)) (normalNormalizer_pos n)

/-- The exact normalization constant on all m=n+1 positive coordinates:
the classical Laguerre–Selberg Gamma product. -/
def laguerreGammaProduct (n : ℕ) (α a : ℝ) : ℝ :=
  ∏ j : Fin (n+1),Real.Gamma (diagShape α a j)*
    Real.Gamma (1+((j.val:ℝ)+1)*α)/Real.Gamma (1+α)

theorem laguerreGammaProduct_eq {n : ℕ} {α a : ℝ} (hα : 0<α) :
    laguerreGammaProduct n α a=mehtaGammaProduct α (n+1)*diagNormalizer n α a/normalNormalizer n := by
  have h : normalNormalizer n≠0 := (normalNormalizer_pos n).ne'
  unfold laguerreGammaProduct mehtaGammaProduct
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib]
  change diagNormalizer n α a*(∏ j : Fin (n+1),Gamma (1+((j.val:ℝ)+1)*α))/(∏ _ : Fin (n+1),Gamma (1+α))=
    normalNormalizer n*(∏ j : Fin (n+1),Gamma (1+((j.val:ℝ)+1)*α)/Gamma (1+α))*
      diagNormalizer n α a/normalNormalizer n
  rw [Finset.prod_div_distrib]
  field_simp [h]
  <;> ring
  <;> congr 1
  <;> apply Finset.prod_congr rfl
  <;> intro i _
  <;> congr 1
  <;> ring

theorem laguerreGammaProduct_factorial_ordered {n : ℕ} {α a : ℝ} (hα : 0<α) :
    laguerreGammaProduct n α a=((n+1).factorial:ℝ)*laguerreOrderedZ n α a := by
  rw [laguerreGammaProduct_eq hα,mehtaGammaProduct_factorial_ordered α hα,laguerreOrderedZ]
  ring

theorem laguerreGammaProduct_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    0<laguerreGammaProduct n α a := by
  rw [laguerreGammaProduct_factorial_ordered hα]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (laguerreOrderedZ_pos hα ha)

theorem weighted_hermite_density {n : ℕ} {α a Z : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a)
    (hZ : 0<Z) (x : Fin (n+1)→ℝ) :
    ENNReal.ofReal (hermiteWeight α x/Z)*spectralTilt α a x=
      ENNReal.ofReal (laguerreWeight α a x/(Z*diagNormalizer n α a/normalNormalizer n)) := by
  by_cases hx : x∈positiveSpectrum (n+1)
  · rw [spectralTilt,laguerreWeight,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      ← ENNReal.ofReal_mul (div_nonneg (hermiteWeight_nonneg _ _) hZ.le)]
    congr 1
    unfold hermiteWeight
    have he : Real.exp (-(∑ i,x i))=
        Real.exp (-hermiteEnergy x/2)*Real.exp (-(∑ i,x i)+hermiteEnergy x/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    field_simp [hZ.ne',(diagNormalizer_pos hα ha).ne',(normalNormalizer_pos n).ne']
    <;> ring
  · simp [laguerreWeight,spectralTilt,hx]

def orderedLaguerrePDF {n : ℕ} (α a : ℝ) (x : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  (orderedChamber (n+1)).indicator
    (fun z=>ENNReal.ofReal (laguerreWeight α a z/laguerreOrderedZ n α a)) x

theorem measurable_orderedLaguerrePDF {n : ℕ} (α a : ℝ) :
    Measurable (orderedLaguerrePDF (n:=n) α a) :=
  (ENNReal.measurable_ofReal.comp ((measurable_laguerreWeight α a).div_const _)).indicator
    (measurableSet_orderedChamber _)

def orderedLaguerreLaw (α a : ℝ) (n : ℕ) : Measure (Fin (n+1)→ℝ) :=
  volume.withDensity (orderedLaguerrePDF α a)

theorem orderedLaguerreLaw_tilt {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    orderedLaguerreLaw α a n=(orderedHermiteLaw α (n+1)).withDensity (spectralTilt α a) := by
  rw [orderedLaguerreLaw,orderedHermiteLaw,← withDensity_mul _ (measurable_orderedHermitePDF α)
    (measurable_spectralTilt α a)]
  congr 1
  funext x
  change orderedLaguerrePDF α a x=orderedHermitePDF α x*spectralTilt α a x
  by_cases hx : x∈orderedChamber (n+1)
  · rw [orderedLaguerrePDF,orderedHermitePDF,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      weighted_hermite_density hα ha (hermiteOrderedZ_pos α hα _),laguerreOrderedZ]
  · simp [orderedLaguerrePDF,orderedHermitePDF,hx]

/-- Dumitriu–Edelman Theorem 3.4: the exact joint law for all positive
beta=2α and a>(m−1)α, in the unit-rate Gamma scale. -/
theorem betaLaguerreSpectral_law {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    Measure.map betaHermiteSpectralCoordinates (betaLaguerreMatrixLaw α a n)=
      (orderedLaguerreLaw α a n).prod (dirichletLaw (fun _ : Fin (n+1)=>α)) := by
  let S := betaHermiteSpectralCoordinates (n:=n)
  let H := betaHermiteMatrixLaw α n
  let L := orderedHermiteLaw α (n+1)
  let Q := dirichletLaw (fun _ : Fin (n+1)=>α)
  haveI : IsProbabilityMeasure L:=orderedHermiteLaw_probability α hα n
  haveI : IsProbabilityMeasure Q:=dirichletLaw_probability _ (fun _=>hα)
  rw [betaLaguerreMatrixLaw_tilt hα ha,orderedLaguerreLaw_tilt hα ha]
  change Measure.map S (H.withDensity (matrixTilt α a))=(L.withDensity (spectralTilt α a)).prod Q
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_betaHermiteSpectralCoordinates n)]
  have h1 : Measurable (fun A=>f (S A)):=hf.comp (measurable_betaHermiteSpectralCoordinates n)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_matrixTilt α a) h1]
  have he : (∫⁻ A,matrixTilt α a A*f (S A) ∂H)=
      ∫⁻ A,spectralTilt α a (S A).1*f (S A) ∂H := by
    apply lintegral_congr_ae
    filter_upwards [matrixTilt_ae_spectral (a:=a) hα] with A h
    exact congrArg (fun t=>t*f (S A)) h
  change (∫⁻ A,matrixTilt α a A*f (S A) ∂H)=_
  rw [he]
  have h2 : Measurable (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>spectralTilt α a p.1*f p) :=
    ((measurable_spectralTilt α a).comp measurable_fst).mul hf
  change (∫⁻ A,(fun p=>spectralTilt α a p.1*f p) (S A) ∂H)=_
  rw [← lintegral_map h2 (measurable_betaHermiteSpectralCoordinates n)]
  change (∫⁻ p,spectralTilt α a p.1*f p ∂Measure.map S H)=_
  rw [show Measure.map S H=L.prod Q from betaHermiteSpectralCoordinates_law α hα n,
    prod_withDensity_left (measurable_spectralTilt α a)]
  have h3 : Measurable (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>spectralTilt α a p.1) :=
    (measurable_spectralTilt α a).comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ h3 hf]
  rfl

theorem betaLaguerreFullSpectral_law {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    Measure.map (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>
      ((betaHermiteSpectralCoordinates A).1,fullDirichletCoordinates (betaHermiteSpectralCoordinates A).2))
      (betaLaguerreMatrixLaw α a n)=
      (orderedLaguerreLaw α a n).prod
        (Measure.map fullDirichletCoordinates (dirichletLaw (fun _ : Fin (n+1)=>α))) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have hm : Measurable (Prod.map (id : (Fin (n+1)→ℝ)→(Fin (n+1)→ℝ)) (fullDirichletCoordinates (n:=n))) :=
    measurable_id.prodMap (continuous_fullDirichletCoordinates n).measurable
  change Measure.map (Prod.map id fullDirichletCoordinates ∘ betaHermiteSpectralCoordinates) _=_
  rw [← Measure.map_map hm (measurable_betaHermiteSpectralCoordinates n),betaLaguerreSpectral_law hα ha,
    ← Measure.map_prod_map _ _ measurable_id (continuous_fullDirichletCoordinates n).measurable,
    Measure.map_id]

/-- The decoded eigenvalues and weights are actual native simple
positive eigenvalues and squared coordinates of the orthonormal
eigenbasis of the genuine bidiagonal Gram matrix. -/
theorem betaLaguerreSpectral_ae_actual {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    ∀ᵐ A ∂betaLaguerreMatrixLaw α a n,
      ∃ hA : A.IsHermitian,
        let p:=betaHermiteSpectralCoordinates A
        A.PosDef ∧ StrictMono p.1 ∧ (∀ i,0<p.1 i) ∧ p.2∈openDirichletSimplex n ∧
          Set.range hA.eigenvalues=Set.range p.1 ∧ Function.Injective hA.eigenvalues ∧
          ∀ i j : Fin (n+1),hA.eigenvalues i=p.1 j →
            fullDirichletCoordinates p.2 j=
              ((hA.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 i)^2 := by
  rw [betaLaguerreMatrixLaw_tilt hα ha]
  have hactual := (withDensity_absolutelyContinuous (betaHermiteMatrixLaw α n) (matrixTilt α a)).ae_le
    (betaHermiteSpectralCoordinates_ae_actual α hα n)
  have hp : ∀ᵐ A ∂(betaHermiteMatrixLaw α n).withDensity (matrixTilt α a),A.PosDef := by
    rw [ae_withDensity_iff (measurable_matrixTilt α a)]
    exact Filter.Eventually.of_forall fun A h=>by
      by_contra hn
      exact h (Set.indicator_of_notMem (show A∉{B | B.PosDef} from hn) _)
  filter_upwards [hactual,hp] with A h hpd
  obtain ⟨hA,hx,hu,hr,hi,hw⟩:=h
  refine ⟨hA,hpd,hx,?_,hu,hr,hi,hw⟩
  intro i
  obtain ⟨j,hj⟩ : (betaHermiteSpectralCoordinates A).1 i∈Set.range hA.eigenvalues := by
    rw [hr];exact ⟨i,rfl⟩
  rw [← hj]
  exact hA.posDef_iff_eigenvalues_pos.mp hpd j

theorem orderedLaguerreLaw_probability {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    IsProbabilityMeasure (orderedLaguerreLaw α a n) := by
  haveI := betaLaguerreMatrixLaw_probability hα ha
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have h := congrArg (fun μ : Measure ((Fin (n+1)→ℝ)×(Fin n→ℝ))=>μ Set.univ)
    (betaLaguerreSpectral_law hα ha)
  rw [Measure.map_apply (measurable_betaHermiteSpectralCoordinates n) MeasurableSet.univ,
    Set.preimage_univ,measure_univ (μ:=betaLaguerreMatrixLaw α a n),← Set.univ_prod_univ,Measure.prod_prod,
    measure_univ (μ:=dirichletLaw (fun _ : Fin (n+1)=>α)),mul_one] at h
  exact ⟨h.symm⟩

/-- The unordered law on the entire positive eigenvalue space, tested
against every measurable nonnegative symmetric function. -/
theorem laguerre_unordered_symmetric {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a)
    (f : (Fin (n+1)→ℝ)→ℝ≥0∞) (hf : Measurable f)
    (hperm : ∀ x (σ : Equiv.Perm (Fin (n+1))),f (x∘σ)=f x) :
    (∫⁻ x,f x ∂orderedLaguerreLaw α a n)=
      ∫⁻ x,f x ∂volume.withDensity (fun z=>ENNReal.ofReal (laguerreWeight α a z/laguerreGammaProduct n α a)) := by
  rw [orderedLaguerreLaw_tilt hα ha,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_spectralTilt α a) hf]
  have hm : Measurable (fun x=>spectralTilt α a x*f x):=(measurable_spectralTilt α a).mul hf
  have hs := hermite_unordered_symmetric α hα (n+1) (fun x=>spectralTilt α a x*f x) hm
    (fun x σ=>by rw [spectralTilt_perm,hperm])
  change (∫⁻ x,spectralTilt α a x*f x ∂orderedHermiteLaw α (n+1))=_
  have hLagMeas : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (laguerreWeight α a x/laguerreGammaProduct n α a)) :=
    ENNReal.measurable_ofReal.comp ((measurable_laguerreWeight α a).div_const _)
  rw [hs,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hLagMeas hf]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (hermiteWeight α x/mehtaGammaProduct α (n+1))*(spectralTilt α a x*f x)=
    ENNReal.ofReal (laguerreWeight α a x/laguerreGammaProduct n α a)*f x
  have hM : 0<mehtaGammaProduct α (n+1) := by
    rw [mehtaGammaProduct_factorial_ordered α hα]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hermiteOrderedZ_pos α hα _)
  rw [← mul_assoc,weighted_hermite_density hα ha hM,← laguerreGammaProduct_eq hα]

/-- Exact all-positive-beta Laguerre Gamma integral including every
admissible real a, not merely the integer Wishart parameters. -/
theorem laguerre_lintegral {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    (∫⁻ x : Fin (n+1)→ℝ,ENNReal.ofReal (laguerreWeight α a x))=
      ENNReal.ofReal (laguerreGammaProduct n α a) := by
  haveI := orderedLaguerreLaw_probability hα ha
  let Z:=laguerreGammaProduct n α a
  have hZ : 0<Z:=laguerreGammaProduct_pos hα ha
  have h := laguerre_unordered_symmetric hα ha (fun _=>1) measurable_const (fun _ _=>rfl)
  rw [lintegral_const,measure_univ,mul_one,lintegral_const,one_mul,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  change 1=∫⁻ x,ENNReal.ofReal (laguerreWeight α a x/Z) at h
  have he (x : Fin (n+1)→ℝ) : ENNReal.ofReal (laguerreWeight α a x/Z)=
      ENNReal.ofReal Z⁻¹*ENNReal.ofReal (laguerreWeight α a x) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    congr 1
    ring
  simp_rw [he] at h
  have hm : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (laguerreWeight α a x)) :=
    ENNReal.measurable_ofReal.comp (measurable_laguerreWeight α a)
  rw [lintegral_const_mul'' _ hm.aemeasurable] at h
  have hmul : ENNReal.ofReal Z*ENNReal.ofReal Z⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hZ.le,mul_inv_cancel₀ hZ.ne',ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal Z*(ENNReal.ofReal Z⁻¹*(∫⁻ x,ENNReal.ofReal (laguerreWeight α a x))) := by
      rw [← mul_assoc,hmul,one_mul]
    _=_ := by rw [← h,mul_one]

/-- Original chi convention: the published bidiagonal factor has
each entry multiplied by sqrt(2), so its native Gram matrix is 2L.
This restores the original half-rate normalization by dilation of all
eigenvalues, without modifying the endpoint weights. -/
theorem chi_bidiagonal_gram_scale {n : ℕ} (t : Fin (n+1)→ℝ) (s : Fin n→ℝ) :
    (Real.sqrt 2 • betaLaguerreB n t s)*(Real.sqrt 2 • betaLaguerreB n t s)ᵀ=
      (2:ℝ) • (betaLaguerreB n t s*(betaLaguerreB n t s)ᵀ) := by
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,Real.sq_sqrt (by norm_num)]


/-- The original (unscaled chi) probability law on actual Gram
matrices. Its dilation is precisely the unit-rate formulation above. -/
def chiLaguerreMatrixLaw (α a : ℝ) (n : ℕ) : Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  Measure.map (fun A=> (2:ℝ) • A) (betaLaguerreMatrixLaw α a n)

theorem chiLaguerreMatrixLaw_entries (α a : ℝ) (n : ℕ) :
    chiLaguerreMatrixLaw α a n=
      Measure.map (fun z : Coord n→ℝ=>
        (Real.sqrt 2 • betaLaguerreB n (tCoord z) (sCoord z))*
          (Real.sqrt 2 • betaLaguerreB n (tCoord z) (sCoord z))ᵀ) (lagEntryLaw n α a) := by
  rw [chiLaguerreMatrixLaw,betaLaguerreMatrixLaw,Measure.map_map
    (by fun_prop : Measurable (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>(2:ℝ) • A))
    (continuous_gramMap n).measurable]
  congr 1
  funext z
  exact (chi_bidiagonal_gram_scale (tCoord z) (sCoord z)).symm

def chiLaguerreSpectralCoordinates {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (Fin (n+1)→ℝ)×(Fin n→ℝ) :=
  let p:=betaHermiteSpectralCoordinates ((1/2:ℝ) • A)
  ((2:ℝ) • p.1,p.2)

theorem measurable_chiLaguerreSpectralCoordinates (n : ℕ) :
    Measurable (chiLaguerreSpectralCoordinates (n:=n)) := by
  unfold chiLaguerreSpectralCoordinates
  have h : Measurable (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>
      betaHermiteSpectralCoordinates ((1/2:ℝ) • A)) :=
    (measurable_betaHermiteSpectralCoordinates n).comp (by fun_prop)
  exact ((measurable_const : Measurable (fun _ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>(2:ℝ))).smul h.fst).prodMk h.snd

/-- The original unscaled theorem: λ is dilated by 2 and the
independent Dirichlet weight is exactly unchanged. -/
theorem chiLaguerreSpectral_law {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    Measure.map chiLaguerreSpectralCoordinates (chiLaguerreMatrixLaw α a n)=
      (Measure.map (fun x : Fin (n+1)→ℝ=>(2:ℝ) • x) (orderedLaguerreLaw α a n)).prod
        (dirichletLaw (fun _ : Fin (n+1)=>α)) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have hm : Measurable (fun x : Fin (n+1)→ℝ=>(2:ℝ) • x) := by fun_prop
  rw [chiLaguerreMatrixLaw,Measure.map_map (measurable_chiLaguerreSpectralCoordinates n)
    (by fun_prop : Measurable (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>(2:ℝ) • A))]
  have he : (chiLaguerreSpectralCoordinates ∘ (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>(2:ℝ) • A))=
      (Prod.map (fun x : Fin (n+1)→ℝ=>(2:ℝ) • x) (id : (Fin n→ℝ)→(Fin n→ℝ)))∘betaHermiteSpectralCoordinates := by
    funext A
    simp [chiLaguerreSpectralCoordinates,smul_smul,Prod.map]
  rw [he,← Measure.map_map (hm.prodMap measurable_id) (measurable_betaHermiteSpectralCoordinates n),
    betaLaguerreSpectral_law hα ha,
    ← Measure.map_prod_map _ _ hm measurable_id,Measure.map_id]


end TruthMines.Core.Probability.GaussianSpectral.Laguerre
