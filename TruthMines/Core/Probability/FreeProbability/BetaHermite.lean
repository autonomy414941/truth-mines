/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaHermiteLaw
public import TruthMines.Core.Probability.FreeProbability.SelbergIntegral
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Dumitriu–Edelman's beta-Hermite theorem

The actual independent-entry real tridiagonal matrix has the exact
ordered Gaussian Vandermonde law for every β=2α>0. Its endpoint
spectral weights are independent Dirichlet(α,…,α). The density is
normalized by the full Mehta Gamma product.

Reference: I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*,
J. Math. Phys. 43 (2002), Theorem 2.12, including the normalized
chi endpoint coordinates and the Gaussian beta-ensemble density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real Matrix Polynomial
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.Probability.GaussianSpectral

private theorem orderedHermiteLaw_one (α : ℝ) (hα : 0<α) :
    orderedHermiteLaw α 1=Measure.pi (fun _ : Fin 1=>gaussianReal 0 1) := by
  let f : Fin 1→ℝ→ℝ≥0∞ := fun _=>gaussianPDF 0 1
  have hf (i : Fin 1) : Measurable (f i) := measurable_gaussianPDF 0 1
  have hσ (i : Fin 1) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    rw [show (volume : Measure ℝ).withDensity (f i)=gaussianReal 0 1 by
      exact (gaussianReal_of_var_ne_zero _ (by norm_num)).symm]
    infer_instance
  have hp := @finite_pi_withDensity (Fin 1) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hσ
  simp only [f,← gaussianReal_of_var_ne_zero (0:ℝ) (by norm_num : (1:ℝ≥0)≠0),volume_pi] at hp
  rw [hp,orderedHermiteLaw]
  congr 1
  funext x
  have hx : StrictMono x := by
    intro i j hij
    have h : i=j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl i hij).elim
  have hd : dixonVandermonde x=1 := by
    simp [dixonVandermonde,Matrix.det_unique,Matrix.vandermonde_apply]
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  rw [orderedHermitePDF,Set.indicator_of_mem (show x∈orderedChamber 1 from hx),hermiteWeight,
    hd,Real.one_rpow,one_mul]
  simp only [hermiteOrderedZ,one_mul, Nat.cast_one,Real.Gamma_pos_of_pos hα,hermiteEnergy,Fin.sum_univ_one]
  norm_num
  rw [mul_div_cancel_right₀ _ hG]
  simp [f,Fin.prod_univ_one,gaussianPDF,gaussianPDFReal,div_eq_mul_inv,mul_comm,Real.sqrt_mul (by positivity : 0≤(2:ℝ))]

private theorem gammaDirichlet_empty (α : ℝ) (hα : 0<α) :
    Measure.pi (gammaSubdiagonal α 0)=dirichletLaw (fun _ : Fin 1=>α) := by
  haveI (i : Fin 0) : IsProbabilityMeasure (gammaSubdiagonal α 0 i) := Fin.elim0 i
  haveI : IsProbabilityMeasure (Measure.pi (gammaSubdiagonal α 0)) := by infer_instance
  haveI : IsProbabilityMeasure (dirichletLaw (fun _ : Fin 1=>α)) := dirichletLaw_probability _ (fun _=>hα)
  apply Measure.ext
  intro s hs
  by_cases he : s=∅
  · simp [he]
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    have hu : s=Set.univ := by
      ext y
      simp only [Set.mem_univ,iff_true]
      simpa only [Subsingleton.elim y x] using hx
    simp [hu]

private theorem betaHermite_signature_one (p : (Fin 1→ℝ)×(Fin 0→ℝ)) :
    jacobiSignature (betaHermiteMatrix 0 p.1 p.2)=spectrumSignature p := by
  simp [jacobiSignature,betaHermiteMatrix,hermiteSingleton_charpoly,hermiteSingleton_minor_charpoly,
    spectrumSignature,dixonRootPoly,dixonMixturePoly,fullDirichletCoordinates,dixonNodePoly,
    Fin.prod_univ_one,Fin.sum_univ_one]
  have hh : (Fin.snoc p.2 (1:ℝ) : Fin 1→ℝ) 0=1 := by
    change (Fin.snoc p.2 (1:ℝ) : Fin 1→ℝ) (Fin.last 0)=1
    rw [Fin.snoc_last]
  rw [hh,Polynomial.C_1]

private theorem gamma_ae_nonneg (a : ℝ) :
    ∀ᵐ r : ℝ ∂gammaMeasure a 1,0≤r := by
  rw [ae_iff,show {r:ℝ | ¬0≤r}=Set.Iio 0 by ext r;simp, gammaMeasure_positiveDensity,
    withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun (g:=fun _=>0) measurableSet_Iio]
  · simp
  · intro r hr
    exact if_neg (not_lt_of_ge (le_of_lt hr))

/-- The exact joint law of the native characteristic polynomial and its
endpoint-deleted principal minor for all β>0 and positive ranks. -/
theorem betaHermiteSignature_law (α : ℝ) (hα : 0<α) (n : ℕ) :
    Measure.map jacobiSignature (betaHermiteMatrixLaw α n)=hermiteSignatureLaw α n := by
  induction n with
  | zero =>
    rw [betaHermiteMatrixLaw_entries α hα 0,hermiteSignatureLaw,
      Measure.map_map (continuous_jacobiSignature 0).measurable (continuous_betaHermiteMatrix 0).measurable,
      ← orderedHermiteLaw_one α hα,gammaDirichlet_empty α hα]
    congr 1
    funext p
    exact betaHermite_signature_one p
  | succ n ih =>
    let T := betaHermiteMatrixLaw α n
    let R := (gaussianReal 0 1).prod (gammaMeasure (((n+1:ℕ):ℝ)*α) 1)
    haveI : IsProbabilityMeasure T := betaHermiteMatrixLaw_probability α hα n
    haveI : IsProbabilityMeasure (gammaMeasure (((n+1:ℕ):ℝ)*α) 1) :=
      isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) hα) zero_lt_one
    have hp := Measure.map_prod_map T R (continuous_jacobiSignature n).measurable
      (measurable_id : Measurable (id : ℝ×ℝ→ℝ×ℝ))
    rw [Measure.map_id,show Measure.map jacobiSignature T=hermiteSignatureLaw α n from ih] at hp
    have hr : ∀ᵐ p : ℝ×ℝ ∂R,0≤p.2 := Measure.quasiMeasurePreserving_snd.ae (gamma_ae_nonneg _)
    have hr' : ∀ᵐ p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ×(ℝ×ℝ) ∂T.prod R,0≤p.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae hr
    have he : (jacobiSignature ∘ hermiteBorderMap n)=ᵐ[T.prod R]
      (borderSignature n ∘ Prod.map jacobiSignature id) := by
      filter_upwards [hr'] with p hp
      exact signature_hermiteBorder p.1 p.2.1 p.2.2 hp
    change Measure.map jacobiSignature (Measure.map (hermiteBorderMap n) (T.prod R))=_
    rw [Measure.map_map (continuous_jacobiSignature (n+1)).measurable
      (continuous_hermiteBorderMap n).measurable,Measure.map_congr he,
      ← Measure.map_map (continuous_borderSignature n).measurable
        ((continuous_jacobiSignature n).measurable.prodMap measurable_id),← hp]
    exact hermiteSignatureLaw_transition α hα n

theorem orderedHermiteLaw_probability (α : ℝ) (hα : 0<α) (n : ℕ) :
    IsProbabilityMeasure (orderedHermiteLaw α (n+1)) := by
  haveI := betaHermiteMatrixLaw_probability α hα n
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have h := congrArg (fun μ=>μ Set.univ) (betaHermiteSignature_law α hα n)
  rw [Measure.map_apply (continuous_jacobiSignature n).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ,hermiteSignatureLaw,
    Measure.map_apply (continuous_spectrumSignature n).measurable MeasurableSet.univ,
    Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod] at h
  have hd : dirichletLaw (fun _ : Fin (n+1)=>α) Set.univ=1 := measure_univ
  rw [hd,mul_one] at h
  exact ⟨h.symm⟩

/-- The ordered Mehta normalization, derived from the actual matrix law. -/
theorem hermiteOrdered_lintegral (α : ℝ) (hα : 0<α) (n : ℕ) :
    (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (hermiteWeight α x))=
      ENNReal.ofReal (hermiteOrderedZ α (n+1)) := by
  let Z := hermiteOrderedZ α (n+1)
  have hZ : 0<Z := hermiteOrderedZ_pos α hα _
  haveI := orderedHermiteLaw_probability α hα n
  have h : orderedHermiteLaw α (n+1) Set.univ=1 := measure_univ
  rw [orderedHermiteLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  unfold orderedHermitePDF at h
  rw [lintegral_indicator (measurableSet_orderedChamber _)] at h
  have he (x : Fin (n+1)→ℝ) : ENNReal.ofReal (hermiteWeight α x/Z)=
      ENNReal.ofReal Z⁻¹*ENNReal.ofReal (hermiteWeight α x) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    congr 1;ring
  change (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (hermiteWeight α x/Z))=1 at h
  simp_rw [he] at h
  have hm : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (hermiteWeight α x)) :=
    ENNReal.measurable_ofReal.comp (measurable_hermiteWeight α)
  rw [lintegral_const_mul'' _ hm.aemeasurable] at h
  have hmul : ENNReal.ofReal Z*ENNReal.ofReal Z⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hZ.le,mul_inv_cancel₀ hZ.ne',ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal Z*(ENNReal.ofReal Z⁻¹*
      (∫⁻ x in orderedChamber (n+1),ENNReal.ofReal (hermiteWeight α x))) := by rw [← mul_assoc,hmul,one_mul]
    _=_ := by rw [h,mul_one]

private theorem hermiteWeight_perm {n : ℕ} (α : ℝ) (x : Fin n→ℝ) (σ : Equiv.Perm (Fin n)) :
    hermiteWeight α (x∘σ)=hermiteWeight α x := by
  have he : hermiteEnergy (x∘σ)=hermiteEnergy x := by
    unfold hermiteEnergy
    exact Equiv.sum_comp σ (fun i : Fin n=>(x i)^2)
  have hv : Matrix.vandermonde (x∘σ)=(Matrix.vandermonde x).submatrix σ (Equiv.refl _) := by
    ext i j : 1
    rfl
  unfold hermiteWeight dixonVandermonde
  rw [he,hv,Matrix.abs_det_submatrix_equiv_equiv]

private theorem hermiteWeight_collision {n : ℕ} (α : ℝ) (hα : 0<α) (x : Fin n→ℝ)
    (hx : ¬Function.Injective x) : hermiteWeight α x=0 := by
  have hdet : (Matrix.vandermonde x).det=0 :=
    not_ne_iff.mp (fun h=>hx (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [hermiteWeight,dixonVandermonde,hdet,Real.zero_rpow (by positivity : 2*α≠0)]

/-- A measurable symmetric integrand vanishing on collisions has the
full-space integral equal to n! times its strictly ordered integral. -/
theorem symmetric_lintegral_factorial (n : ℕ) (F : (Fin n→ℝ)→ℝ≥0∞) (hF : Measurable F)
    (hperm : ∀ x (σ : Equiv.Perm (Fin n)),F (x∘σ)=F x)
    (hzero : ∀ x,¬Function.Injective x→F x=0) :
    (∫⁻ x,F x)=(n.factorial:ℝ≥0∞)*(∫⁻ x in orderedChamber n,F x) := by
  classical
  let S (σ : Equiv.Perm (Fin n)) := (fun x : Fin n→ℝ=>x∘σ)⁻¹' orderedChamber n
  have hS (σ : Equiv.Perm (Fin n)) : MeasurableSet (S σ) :=
    (measurableSet_orderedChamber _).preimage (measurable_permCoord σ)
  have he (x : Fin n→ℝ) : F x=∑ σ : Equiv.Perm (Fin n),(S σ).indicator F x := by
    by_cases hi : Function.Injective x
    · obtain ⟨σ,hσ⟩ := exists_strictMono_perm x hi
      have hs : x∈S σ := hσ
      rw [Finset.sum_eq_single σ,Set.indicator_of_mem hs]
      · intro τ _ hne
        exact Set.indicator_of_notMem (fun ht=>hne (strictMono_perm_unique x τ σ ht hσ)) _
      · simp
    · simp [hzero x hi,Set.indicator_apply]
  rw [show (∫⁻ x,F x)=∫⁻ x,∑ σ : Equiv.Perm (Fin n),(S σ).indicator F x from lintegral_congr he]
  rw [lintegral_finsetSum _ (fun σ _=>hF.indicator (hS σ))]
  simp_rw [lintegral_indicator (hS _)]
  have hperm' (σ : Equiv.Perm (Fin n)) : (∫⁻ x in S σ,F x)=∫⁻ x in orderedChamber n,F x := by
    have h := setLIntegral_map (μ:=(volume : Measure (Fin n→ℝ))) (s:=orderedChamber n)
      (measurableSet_orderedChamber _) hF (measurable_permCoord σ)
    rw [(preserving_permCoord σ).map_eq] at h
    simp_rw [hperm] at h
    exact h.symm
  simp_rw [hperm']
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_perm]

/-- Permutation chambers cover the Gaussian Vandermonde integral,
with the collision locus having zero integrand. -/
theorem hermiteFull_lintegral_factorial (α : ℝ) (hα : 0<α) (n : ℕ) :
    (∫⁻ x : Fin n→ℝ,ENNReal.ofReal (hermiteWeight α x))=
      (n.factorial:ℝ≥0∞)*(∫⁻ x in orderedChamber n,ENNReal.ofReal (hermiteWeight α x)) :=
  symmetric_lintegral_factorial n _ (ENNReal.measurable_ofReal.comp (measurable_hermiteWeight α))
    (fun x σ=>by rw [hermiteWeight_perm]) (fun x h=>by rw [hermiteWeight_collision α hα x h,ENNReal.ofReal_zero])

theorem hermiteOrderedZ_product (α : ℝ) (hα : 0<α) (n : ℕ) :
    hermiteOrderedZ α n=(Real.sqrt (2*Real.pi))^n*
      (∏ j : Fin n,Real.Gamma (((j.val:ℝ)+1)*α))/(Real.Gamma α)^n := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  induction n with
  | zero=>simp [hermiteOrderedZ]
  | succ n ih =>
    rw [hermiteOrderedZ,ih,Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,pow_succ]
    field_simp [hG]
    <;> ring
    <;> apply Finset.prod_congr rfl
    <;> intro i _
    <;> congr 1
    <;> ring

/-- The classical Mehta normalization for beta=2α. -/
def mehtaGammaProduct (α : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (2*Real.pi))^n*∏ j : Fin n,
    Real.Gamma (1+((j.val:ℝ)+1)*α)/Real.Gamma (1+α)

theorem mehtaGammaProduct_factorial_ordered (α : ℝ) (hα : 0<α) (n : ℕ) :
    mehtaGammaProduct α n=(n.factorial:ℝ)*hermiteOrderedZ α n := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have he (j : Fin n) : Real.Gamma (1+((j.val:ℝ)+1)*α)/Real.Gamma (1+α)=
      ((j.val:ℝ)+1)*Real.Gamma (((j.val:ℝ)+1)*α)/Real.Gamma α := by
    rw [add_comm 1,add_comm 1,Real.Gamma_add_one (by positivity : ((j.val:ℝ)+1)*α≠0),
      Real.Gamma_add_one hα.ne']
    field_simp [hα.ne',hG]
  unfold mehtaGammaProduct
  simp_rw [he,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rw [factorial_eq_fin_real_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hermiteOrderedZ_product α hα]
  ring

/-- Mehta's Gaussian beta integral on the full real coordinate space,
with all positive real β=2α, including rank zero. -/
theorem mehta_lintegral (α : ℝ) (hα : 0<α) (n : ℕ) :
    (∫⁻ x : Fin n→ℝ,ENNReal.ofReal (hermiteWeight α x))=ENNReal.ofReal (mehtaGammaProduct α n) := by
  cases n with
  | zero =>
    simp [hermiteWeight,hermiteEnergy,dixonVandermonde,mehtaGammaProduct,volume_pi,Measure.pi_univ]
  | succ n =>
    rw [hermiteFull_lintegral_factorial α hα,hermiteOrdered_lintegral α hα,
      mehtaGammaProduct_factorial_ordered α hα]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The unordered Gaussian beta ensemble, tested against every
nonnegative measurable symmetric observable. This is the exact
full-space density with the Mehta normalizer, not just its mass. -/
theorem hermite_unordered_symmetric (α : ℝ) (hα : 0<α) (n : ℕ)
    (f : (Fin n→ℝ)→ℝ≥0∞) (hf : Measurable f)
    (hperm : ∀ x (σ : Equiv.Perm (Fin n)),f (x∘σ)=f x) :
    (∫⁻ x,f x ∂orderedHermiteLaw α n)=
      ∫⁻ x,f x ∂(volume : Measure (Fin n→ℝ)).withDensity
        (fun z=>ENNReal.ofReal (hermiteWeight α z/mehtaGammaProduct α n)) := by
  let Z := hermiteOrderedZ α n
  let M := mehtaGammaProduct α n
  let F : (Fin n→ℝ)→ℝ≥0∞ := fun x=>ENNReal.ofReal (hermiteWeight α x)*f x
  have hZ : 0<Z := hermiteOrderedZ_pos α hα _
  have hM : M=(n.factorial:ℝ)*Z := mehtaGammaProduct_factorial_ordered α hα n
  have hfac : 0<(n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hMpos : 0<M := by rw [hM];exact mul_pos hfac hZ
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_hermiteWeight α)).mul hf
  have hsym := symmetric_lintegral_factorial n F hF
    (fun x σ=>by simp [F,hermiteWeight_perm,hperm]) (fun x h=>by simp [F,hermiteWeight_collision α hα x h])
  rw [orderedHermiteLaw,lintegral_withDensity_eq_lintegral_mul _ (measurable_orderedHermitePDF α) hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  change (∫⁻ x,orderedHermitePDF α x*f x)=∫⁻ x,ENNReal.ofReal (hermiteWeight α x/M)*f x
  have he (x : Fin n→ℝ) : orderedHermitePDF α x*f x=
      (orderedChamber n).indicator (fun x=>ENNReal.ofReal Z⁻¹*F x) x := by
    by_cases hx : x∈orderedChamber n
    · rw [orderedHermitePDF,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      change ENNReal.ofReal (hermiteWeight α x/Z)*f x=ENNReal.ofReal Z⁻¹*F x
      simp only [F]
      rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
      congr 1
      congr 1
      ring
    · simp [orderedHermitePDF,hx]
  have he' (x : Fin n→ℝ) : ENNReal.ofReal (hermiteWeight α x/M)*f x=ENNReal.ofReal M⁻¹*F x := by
    unfold F
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le)]
    congr 1
    congr 1
    ring
  simp_rw [he,he']
  rw [lintegral_indicator (measurableSet_orderedChamber n),lintegral_const_mul'' _ hF.aemeasurable,
    lintegral_const_mul'' _ hF.aemeasurable,hsym,← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le)]
  congr 1
  rw [hM]
  field_simp [hfac.ne',hZ.ne']

end TruthMines.Core.Probability.GaussianSpectral
