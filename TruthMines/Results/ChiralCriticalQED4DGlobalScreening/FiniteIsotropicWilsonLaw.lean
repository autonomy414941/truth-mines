/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteIsotropicGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonSpinBlocks
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Genuine isotropic Wilson plaquette law

Coordinate transpositions of the actual Euclidean gamma matrices are
implemented by an invertible chiral Clifford intertwiner. Its common
scalar is immaterial to similarity, so no square root is needed.
Site reindexing and this spin similarity give the exact periodic
Wilson determinant. The frozen antiperiodic seam is removed only
inside the genuine harmonic-period-invariant plaquette integral.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem gammaDifference_sq (i j : Fin 4) (hij : i≠j) :
    (euclideanGamma i-euclideanGamma j)*(euclideanGamma i-euclideanGamma j) =
      (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  calc
    _ = euclideanGamma i*euclideanGamma i+euclideanGamma j*euclideanGamma j -
        (euclideanGamma i*euclideanGamma j+euclideanGamma j*euclideanGamma i) := by noncomm_ring
    _ = _ := by rw [euclideanGamma_square,euclideanGamma_square,euclideanGamma_anticommute i j hij,
      sub_zero,two_smul]

private theorem gammaDifference_anticommute_swap (i j : Fin 4) (μ : Fin 4) :
    (euclideanGamma i-euclideanGamma j)*euclideanGamma μ =
      -(euclideanGamma (Equiv.swap i j μ)*(euclideanGamma i-euclideanGamma j)) := by
  by_cases hi : μ=i
  · subst μ
    rw [Equiv.swap_apply_left,Matrix.sub_mul,Matrix.mul_sub,euclideanGamma_square,euclideanGamma_square]
    noncomm_ring
  · by_cases hj : μ=j
    · subst μ
      rw [Equiv.swap_apply_right,Matrix.sub_mul,Matrix.mul_sub,euclideanGamma_square,euclideanGamma_square]
      noncomm_ring
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj,Matrix.sub_mul,Matrix.mul_sub,
        eq_neg_of_add_eq_zero_left (euclideanGamma_anticommute i μ (Ne.symm hi)),
        eq_neg_of_add_eq_zero_left (euclideanGamma_anticommute j μ (Ne.symm hj))]
      noncomm_ring

private theorem chiralSpin_anticommute_gamma (μ : Fin 4) :
    chiralSpin*euclideanGamma μ = -(euclideanGamma μ*chiralSpin) := by
  calc
    _ = (chiralSpin*euclideanGamma μ*chiralSpin)*chiralSpin := by
      simp only [Matrix.mul_assoc,chiralSpin_sq,Matrix.mul_one]
    _ = _ := by rw [chiralSpin_conjugates_gamma,Matrix.neg_mul]

private theorem gammaSwap_similarity (i j : Fin 4) (hij : i≠j) :
    ∃ S T : Matrix (Fin 4) (Fin 4) ℂ, S*T=1 ∧ T*S=1 ∧
      ∀ μ, S*euclideanGamma μ*T=euclideanGamma (Equiv.swap i j μ) := by
  let D := euclideanGamma i-euclideanGamma j
  let S := chiralSpin*D
  let T := (2 : ℂ)⁻¹ • (D*chiralSpin)
  have hD : D*D=(2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := gammaDifference_sq i j hij
  have hST : S*T=1 := by
    unfold S T
    calc
      _ = (2 : ℂ)⁻¹ • (chiralSpin*(D*D)*chiralSpin) := by
        rw [Matrix.mul_smul]; congr 1; noncomm_ring
      _ = _ := by
        rw [hD,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,chiralSpin_sq,smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : ℂ)≠0),one_smul]
  have hTS : T*S=1 := by
    unfold S T
    calc
      _ = (2 : ℂ)⁻¹ • (D*(chiralSpin*chiralSpin)*D) := by
        rw [Matrix.smul_mul]; congr 1; noncomm_ring
      _ = _ := by
        rw [chiralSpin_sq,Matrix.mul_one,hD,smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : ℂ)≠0),one_smul]
  refine ⟨S,T,hST,hTS,fun μ ↦ ?_⟩
  have hDμ : D*euclideanGamma μ=-(euclideanGamma (Equiv.swap i j μ)*D) :=
    gammaDifference_anticommute_swap i j μ
  have hSμ : S*euclideanGamma μ=euclideanGamma (Equiv.swap i j μ)*S := by
    unfold S
    calc
      _ = chiralSpin*(D*euclideanGamma μ) := Matrix.mul_assoc _ _ _
      _ = -(chiralSpin*euclideanGamma (Equiv.swap i j μ))*D := by rw [hDμ]; noncomm_ring
      _ = _ := by rw [chiralSpin_anticommute_gamma,neg_neg,Matrix.mul_assoc]
  rw [hSμ,Matrix.mul_assoc,hST,Matrix.mul_one]

/-- Every permutation of the four actual Clifford generators is an
unsigned spin similarity. Transpositions use a chiral involution times
the difference of the two generators; their product is invertible. -/
theorem euclideanGamma_perm_similarity (σ : Equiv.Perm (Fin 4)) :
    ∃ S T : Matrix (Fin 4) (Fin 4) ℂ, S*T=1 ∧ T*S=1 ∧
      ∀ μ, S*euclideanGamma μ*T=euclideanGamma (σ μ) := by
  refine Equiv.Perm.swap_induction_on σ ?_ (fun τ i j hij ih ↦ ?_)
  · exact ⟨1,1,by simp,by simp,fun _ ↦ by simp⟩
  · obtain ⟨S,T,hST,hTS,hΓ⟩ := ih
    obtain ⟨U,V,hUV,hVU,hΔ⟩ := gammaSwap_similarity i j hij
    refine ⟨U*S,T*V,?_,?_,fun μ ↦ ?_⟩
    · calc
        _ = U*(S*T)*V := by noncomm_ring
        _ = _ := by rw [hST,Matrix.mul_one,hUV]
    · calc
        _ = T*(V*U)*S := by noncomm_ring
        _ = _ := by rw [hVU,Matrix.mul_one,hTS]
    · calc
        _ = U*(S*euclideanGamma μ*T)*V := by noncomm_ring
        _ = _ := by rw [hΓ,hΔ]; rfl

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem wilsonMatrixSpinBlock_permGamma (σ : Equiv.Perm (Fin 4))
    (S T : Matrix (Fin 4) (Fin 4) ℂ) (hST : S*T=1)
    (hΓ : ∀ μ,S*euclideanGamma μ*T=euclideanGamma (σ μ))
    (κ : ℝ) (U : Link4D L → ℂ) (x y : Site4D L) :
    S*wilsonMatrixSpinBlock euclideanGamma κ U x y*T =
      wilsonMatrixSpinBlock (fun μ ↦ euclideanGamma (σ μ)) κ U x y := by
  have hp (μ : Fin 4) : S*(1+euclideanGamma μ)*T=1+euclideanGamma (σ μ) := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hST,hΓ]
  have hm (μ : Fin 4) : S*(1-euclideanGamma μ)*T=1-euclideanGamma (σ μ) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hST,hΓ]
  unfold wilsonMatrixSpinBlock
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hd : S*(if x=y then 1 else 0)*T=(if x=y then 1 else 0) := by by_cases h : x=y <;> simp [h,hST]
  rw [hd,Finset.mul_sum,Finset.sum_mul]
  congr 2
  apply sum_congr rfl
  intro μ _
  rw [Matrix.mul_add,Matrix.add_mul]
  congr 1
  · by_cases h : y=shiftSite x μ
    · rw [ite_eq_left h,ite_eq_left h,Matrix.mul_smul,Matrix.smul_mul,hp]
    · simp [h]
  · by_cases h : x=shiftSite y μ
    · rw [ite_eq_left h,ite_eq_left h,Matrix.mul_smul,Matrix.smul_mul,hm]
    · simp [h]

private theorem wilsonSpinMatrix_permGamma_det (σ : Equiv.Perm (Fin 4))
    (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonSpinMatrix (fun μ ↦ euclideanGamma (σ μ)) κ U).det =
      (wilsonLinkMatrix κ U).det := by
  obtain ⟨S,T,hST,_,hΓ⟩ := euclideanGamma_perm_similarity σ
  have hM : siteSpinLift L S*wilsonLinkMatrix κ U*siteSpinLift L T =
      wilsonSpinMatrix (fun μ ↦ euclideanGamma (σ μ)) κ U := by
    ext p q
    have h := siteSpinBlock_right T (siteSpinLift L S*wilsonLinkMatrix κ U) p.1 q.1
    rw [siteSpinBlock_left,← wilsonSpinMatrix_original κ U] at h
    change siteSpinBlock (siteSpinLift L S*wilsonSpinMatrix euclideanGamma κ U*siteSpinLift L T)
        p.1 q.1 = S*wilsonMatrixSpinBlock euclideanGamma κ U p.1 q.1*T at h
    rw [wilsonMatrixSpinBlock_permGamma σ S T hST hΓ] at h
    rw [← wilsonSpinMatrix_original κ U]
    exact congrFun (congrFun h p.2) q.2
  have hd : (siteSpinLift L S).det*(siteSpinLift L T).det=1 := by
    rw [← Matrix.det_mul,siteSpinLift_mul,hST,siteSpinLift_one,Matrix.det_one]
  rw [← hM,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (wilsonLinkMatrix κ U).det*((siteSpinLift L S).det*(siteSpinLift L T).det) := by ring
    _ = _ := by rw [hd,mul_one]

/-- Exact determinant of the periodic Wilson matrix is unchanged under
the genuine coordinate permutation of its complex link variables. -/
theorem wilsonLinkMatrix_det_perm (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j,L i=L j)
    (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonLinkMatrix κ (fun p ↦ U (isotropicLinkEquiv σ hIso p))).det =
      (wilsonLinkMatrix κ U).det := by
  let E := (isotropicSiteEquiv σ hIso).prodCongr (Equiv.refl (Fin 4))
  let U' : Link4D L → ℂ := fun p ↦ U (isotropicLinkEquiv σ hIso p)
  have hshift (x y : Site4D L) (μ : Fin 4) :
      isotropicSiteEquiv σ hIso y=shiftSite (isotropicSiteEquiv σ hIso x) (σ μ) ↔
        y=shiftSite x μ := by
    rw [← isotropicSiteEquiv_shiftSite]
    exact (isotropicSiteEquiv σ hIso).injective.eq_iff
  have hreindex : (wilsonLinkMatrix κ U).submatrix E E =
      wilsonSpinMatrix (fun μ ↦ euclideanGamma (σ μ)) κ U' := by
    ext p q
    rcases p with ⟨x,i⟩
    rcases q with ⟨y,j⟩
    rw [Matrix.submatrix_apply,← wilsonSpinMatrix_original κ U,wilsonSpinMatrix_entry,wilsonSpinMatrix_entry]
    simp only [show E (x,i)=E (y,j) ↔ (x,i)=(y,j) from E.injective.eq_iff]
    congr 2
    change (∑ μ : Fin 4,
        ((if isotropicSiteEquiv σ hIso y=shiftSite (isotropicSiteEquiv σ hIso x) μ then
            U (isotropicSiteEquiv σ hIso x,μ)*(1+euclideanGamma μ) i j else 0) +
          (if isotropicSiteEquiv σ hIso x=shiftSite (isotropicSiteEquiv σ hIso y) μ then
            star (U (isotropicSiteEquiv σ hIso y,μ))*(1-euclideanGamma μ) i j else 0))) = _
    rw [← Equiv.sum_comp σ (fun μ : Fin 4 ↦
        (if isotropicSiteEquiv σ hIso y=shiftSite (isotropicSiteEquiv σ hIso x) μ then
          U (isotropicSiteEquiv σ hIso x,μ)*(1+euclideanGamma μ) i j else 0) +
        (if isotropicSiteEquiv σ hIso x=shiftSite (isotropicSiteEquiv σ hIso y) μ then
          star (U (isotropicSiteEquiv σ hIso y,μ))*(1-euclideanGamma μ) i j else 0))]
    simp only [hshift,U',isotropicLinkEquiv_apply]
  calc
    _ = (wilsonSpinMatrix (fun μ ↦ euclideanGamma (σ μ)) κ U').det :=
      (wilsonSpinMatrix_permGamma_det σ κ U').symm
    _ = _ := by rw [← hreindex,Matrix.det_submatrix_equiv_self]

/-- Periodic representative used only in the harmonic-period-invariant
integrals below. The frozen temporal antiperiodic weight is not changed. -/
def wilsonPeriodicFermionWeight (nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) : ℝ :=
  ((wilsonLinkMatrix κ (periodicLinks e₀ A)).det ^ nf).re

theorem wilsonPeriodicFermionWeight_perm (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j,L i=L j)
    (nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    wilsonPeriodicFermionWeight nf κ e₀ (permRealLinks σ hIso A)=
      wilsonPeriodicFermionWeight nf κ e₀ A := by
  unfold wilsonPeriodicFermionWeight
  rw [periodicLinks_permRealLinks,wilsonLinkMatrix_det_perm]

theorem wilsonPeriodicFermionWeight_period (hSize : ∀ i,1<L i)
    (nf : ℕ) (κ e₀ : ℝ) (he : 0<e₀) (α : Fin 4) (A : NoncompactGaugeConfig L) :
    wilsonPeriodicFermionWeight nf κ e₀ (A+harmonicAngleShift α e₀ (2*Real.pi))=
      wilsonPeriodicFermionWeight nf κ e₀ A := by
  unfold wilsonPeriodicFermionWeight
  rw [← periodicLinks_fullPeriod α (hSize α) e₀ he.ne',wilsonLinkMatrix_det_phase _ _ (axisSitePhase_unit α _)]

theorem wilsonFermionWeight_halfPeriod (h0 : 1<L 0) (nf : ℕ) (κ e₀ : ℝ)
    (he : 0<e₀) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ A =
      wilsonPeriodicFermionWeight nf κ e₀ (A+harmonicAngleShift 0 e₀ Real.pi) := by
  unfold wilsonFermionWeight wilsonPeriodicFermionWeight
  rw [wilsonDiracMatrix_det_periodicHalfShift h0 κ e₀ he.ne']

/-- The AP and periodic representations give exactly the same
numerator only for the harmonic-invariant observable, by the true
measure-preserving corrected harmonic half-period map. -/
theorem wilsonFermionIntegral_eq_periodic (hSize : ∀ i,1<L i)
    (nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (F : NoncompactGaugeConfig L→ℝ)
    (hF : ∀ α θ A,F (A+harmonicAngleShift α e₀ θ)=F A) :
    (∫ A,wilsonFermionWeight nf κ e₀ A*F A ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A,wilsonPeriodicFermionWeight nf κ e₀ A*F A ∂originalMaxwellMeasure e₀ ξ := by
  calc
    _ = ∫ A,wilsonPeriodicFermionWeight nf κ e₀ (A+harmonicAngleShift 0 e₀ Real.pi)*
      F (A+harmonicAngleShift 0 e₀ Real.pi) ∂originalMaxwellMeasure e₀ ξ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun A ↦ by
        simp only [wilsonFermionWeight_halfPeriod (hSize 0) nf κ e₀ he,hF])
    _ = _ := originalMaxwell_integral_harmonicHalfShift 0 e₀ ξ he
      (fun A ↦ wilsonPeriodicFermionWeight nf κ e₀ A*F A)
      (fun A ↦ by rw [wilsonPeriodicFermionWeight_period hSize nf κ e₀ he,hF])

theorem wilsonWeightedPlaquetteExpectation_perm (hSize : ∀ i,1<L i)
    (hIso : ∀ i j,L i=L j) (σ : Equiv.Perm (Fin 4))
    (nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (G : PlaquetteConfigZ4→ℝ) :
    fermionWeightedExpectation (L:=L) e₀ ξ (wilsonFermionWeight nf κ e₀)
        (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
      fermionWeightedExpectation (L:=L) e₀ ξ (wilsonFermionWeight nf κ e₀)
        (fun A ↦ G (torusPlaquetteConfigZ4 A)) := by
  unfold fermionWeightedExpectation
  congr 1
  simp_rw [mul_assoc,← originalMaxwell_integral_real]
  rw [wilsonFermionIntegral_eq_periodic hSize nf κ e₀ ξ he
    (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A)))
    (fun α θ A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift]),
    wilsonFermionIntegral_eq_periodic hSize nf κ e₀ ξ he
      (fun A ↦ G (torusPlaquetteConfigZ4 A))
      (fun α θ A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift])]
  simp_rw [← torusPlaquetteConfigZ4_permRealLinks σ hIso]
  have h := originalMaxwell_integral_permRealLinks σ hIso e₀ ξ
    (fun A ↦ wilsonPeriodicFermionWeight nf κ e₀ A*G (torusPlaquetteConfigZ4 A))
  simpa only [wilsonPeriodicFermionWeight_perm] using h

/-- The frozen even-flavor Wilson plaquette probability is invariant
under every hypercubic permutation of the axes on isotropic tori. -/
theorem wilsonPlaquetteProbability_perm (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hIso : ∀ i j,L i=L j) (σ : Equiv.Perm (Fin 4)) :
    Measure.map (permPlaquetteConfigZ4 σ)
      (wilsonPlaquetteProbability (L:=L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4) =
      (wilsonPlaquetteProbability (L:=L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4) := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_permPlaquetteConfigZ4 σ)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ permPlaquetteConfigZ4 σ) F
    ∂(wilsonPlaquetteProbability (L:=L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _
    (f.continuous.comp (continuous_permPlaquetteConfigZ4 σ)),
    integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ f.continuous]
  simp only [Function.comp_apply,← wilsonWeightedExpectation_eq]
  exact wilsonWeightedPlaquetteExpectation_perm hSize hIso σ (2*Nf) κ e₀ ξ he f

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
