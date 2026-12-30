/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalRegulatedReflection
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSplitRestrictedMeasure
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NormalizedHarmonicBoxPeriods
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual finite half, crossing, and scalar product measure

The two strict-half measures are the literal positive regulated
Haar densities. The two crossings retain their independent
gradient Gaussian densities, and the actual scalar interval is
normalized to probability. Bounded continuous physical observables
are integrable for their product, justifying the iterated integral.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

set_option backward.isDefEq.respectTransparency false

open Finset MeasureTheory
open scoped ENNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def crossingPairWeight (α : Fin 4) (v : Bool → TransverseZeroMean L α) : ℝ :=
  Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val)

theorem continuous_crossingPairWeight (α : Fin 4) :
    Continuous (crossingPairWeight (L := L) α) := by
  have hgrad (j : Bool) (p : TransverseLink L α) :
      Continuous (fun v : Bool → TransverseZeroMean L α ↦ transverseGradient α (v j).val p) :=
    (continuous_apply p).comp ((transverseGradientLinear (L := L) α).continuous_of_finiteDimensional.comp
      (continuous_apply j))
  unfold crossingPairWeight axialGradientEnergy
  apply Real.continuous_exp.comp
  apply Continuous.neg
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul
    (continuous_finsetSum _ (fun u _ ↦ continuous_finsetSum _
      (fun μ _ ↦ (hgrad j (u,μ)).pow 2))))

def regulatedCrossingPair (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (Bool → TransverseZeroMean L α) :=
  (crossingPairHaar α b).withDensity fun v ↦ ENNReal.ofReal (crossingPairWeight α v)

theorem regulatedCrossingPair_finite (α : Fin 4)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2) :
    IsFiniteMeasure (regulatedCrossingPair α b) := by
  obtain ⟨c,hc,hce⟩ := crossingPairHaar_linear_fourier α a ha b hQ
    (0 : (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ)
  have he : (∫ v, (crossingPairWeight α v : ℂ) ∂crossingPairHaar α b)=(c:ℂ) := by
    simpa [crossingPairWeight,crossingPairHaar,crossingCharacter] using hce
  have hi : Integrable (fun v ↦ (crossingPairWeight α v : ℂ)) (crossingPairHaar α b) := by
    by_contra hi
    rw [integral_undef hi] at he
    exact (Complex.ofReal_ne_zero.mpr hc.ne') he.symm
  have hir : Integrable (crossingPairWeight α) (crossingPairHaar α b) := by
    refine hi.norm.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    change ‖(crossingPairWeight α v:ℂ)‖=crossingPairWeight α v
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤crossingPairWeight α v from Real.exp_nonneg _)]
  refine ⟨?_⟩
  unfold regulatedCrossingPair
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact hir.lintegral_lt_top

def physicalRegulatedMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (ε e₀ : ℝ) : Measure (CoulombHalfProduct L α M) :=
  ((regulatedHalfMeasure α M hL hM b ε).prod (regulatedHalfMeasure α M hL hM b ε)).prod
    ((regulatedCrossingPair α c).prod (normalizedInterval (Real.pi/e₀)))

/-- The boundary coupling is a literal nonnegative Gaussian with
absolute value at most one. -/
theorem boundaryDifferenceGaussian_norm_le_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ‖boundaryDifferenceGaussian x y‖≤1 := by
  unfold boundaryDifferenceGaussian
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)

theorem continuous_boundaryDifferenceGaussian {ι : Type*} [Fintype ι] :
    Continuous (fun z : (ι→ℝ)×(ι→ℝ) ↦ boundaryDifferenceGaussian z.1 z.2) := by
  unfold boundaryDifferenceGaussian
  fun_prop

theorem continuous_fullHalfCoulombLinks (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (fullHalfCoulombLinks (L := L) α M hL hM) := by
  let T := (twoCutCoulomb (L := L) α M).subtype.comp (halfCoulombEquiv α M hL hM).toLinearMap
  exact T.continuous_of_finiteDimensional

def physicalRegulatedAmplitude (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (h : NoncompactGaugeConfig L) (W : (Link4D L→ℂ)→ℂ)
    (F G : CoulombHalfData L α M→ℂ) (d : CoulombHalfProduct L α M) : ℂ :=
  F d.1.1*star (G d.1.2)*
    W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h)) *
    boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d.1.1)
      (halfBoundaryTrace α M hL hM d.1.2)

theorem continuous_halfProductBoundaryGaussian (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (fun d : CoulombHalfProduct L α M ↦
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d.1.1)
        (halfBoundaryTrace α M hL hM d.1.2)) := by
  let T₁ : CoulombHalfProduct L α M → (Bool × TransverseLink L α → ℝ) :=
    fun d ↦ halfBoundaryTrace α M hL hM d.1.1
  let T₂ : CoulombHalfProduct L α M → (Bool × TransverseLink L α → ℝ) :=
    fun d ↦ halfBoundaryTrace α M hL hM d.1.2
  have hb₁ : Continuous T₁ :=
    (continuous_halfBoundaryTrace (L := L) α M hL hM).comp (continuous_fst.comp continuous_fst)
  have hb₂ : Continuous T₂ :=
    (continuous_halfBoundaryTrace (L := L) α M hL hM).comp (continuous_snd.comp continuous_fst)
  have hd (i : Bool × TransverseLink L α) :
      Continuous (fun d : CoulombHalfProduct L α M ↦ T₁ d i-T₂ d i) :=
    ((continuous_apply i).comp hb₁).sub ((continuous_apply i).comp hb₂)
  have hs : Continuous (fun d : CoulombHalfProduct L α M ↦ ∑ i, (T₁ d i-T₂ d i)^2) :=
    continuous_finsetSum _ fun i _ ↦ (hd i).pow 2
  change Continuous (fun d ↦ boundaryDifferenceGaussian (T₁ d) (T₂ d))
  unfold boundaryDifferenceGaussian
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hs.neg.div_const 2))

theorem continuous_physicalRegulatedAmplitude (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (h : NoncompactGaugeConfig L) (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W)
    (F G : CoulombHalfData L α M→ℂ) (hF : Continuous F) (hG : Continuous G) :
    Continuous (physicalRegulatedAmplitude α M hL hM e₀ h W F G) := by
  have h1 : Continuous (fun d : CoulombHalfProduct L α M ↦ F d.1.1) :=
    hF.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous (fun d : CoulombHalfProduct L α M ↦ star (G d.1.2)) :=
    continuous_star.comp (hG.comp (continuous_snd.comp continuous_fst))
  have h3 : Continuous (fun d : CoulombHalfProduct L α M ↦
      W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h))) :=
    hW.comp ((continuous_periodicLinks (L := L) e₀).comp
      ((continuous_fullHalfCoulombLinks (L := L) α M hL hM).add
        (continuous_const : Continuous (fun _ : CoulombHalfProduct L α M ↦ h))))
  exact ((h1.mul h2).mul h3).mul (continuous_halfProductBoundaryGaussian α M hL hM)

theorem norm_physicalRegulatedAmplitude_le (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (h : NoncompactGaugeConfig L) (W : (Link4D L→ℂ)→ℂ)
    (F G : CoulombHalfData L α M→ℂ) (CF CG CW : ℝ)
    (hCF : 0≤CF) (hCG : 0≤CG) (hCW : 0≤CW)
    (hFb : ∀ x, ‖F x‖≤CF) (hGb : ∀ x, ‖G x‖≤CG)
    (hWb : ∀ U ∈ unitLinkSpace L, ‖W U‖≤CW)
    (d : CoulombHalfProduct L α M) :
    ‖physicalRegulatedAmplitude α M hL hM e₀ h W F G d‖≤CF*CG*CW := by
  unfold physicalRegulatedAmplitude
  simp only [norm_mul,norm_star]
  calc
    _ ≤ CF*CG*CW*1 :=
      mul_le_mul (mul_le_mul (mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hCF)
        (hWb _ (periodicLinks_mem_unitLinkSpace _ _)) (norm_nonneg _) (mul_nonneg hCF hCG))
        (boundaryDifferenceGaussian_norm_le_one _ _) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem physicalCrossingScalar_integral (α : Fin 4)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ : ℝ) (he : 0<e₀) [IsFiniteMeasure (regulatedCrossingPair α c)]
    (P : (Bool → TransverseZeroMean L α)×ℝ→ℂ)
    (hI : Integrable P ((regulatedCrossingPair α c).prod (normalizedInterval (Real.pi/e₀)))) :
    (∫ v : Bool → TransverseZeroMean L α,
      (crossingPairWeight α v:ℂ) * (((Real.pi/e₀:ℝ):ℂ)⁻¹ *
        ∫ s in Set.Ico 0 (Real.pi/e₀),P (v,s)) ∂crossingPairHaar α c) =
      ∫ w,P w ∂(regulatedCrossingPair α c).prod (normalizedInterval (Real.pi/e₀)) := by
  have : IsProbabilityMeasure (normalizedInterval (Real.pi/e₀)) :=
    normalizedInterval_probability _ (div_pos Real.pi_pos he)
  rw [integral_prod P hI]
  unfold regulatedCrossingPair
  rw [integral_withDensity_eq_integral_toReal_smul (continuous_crossingPairWeight α).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v ↦ by
    change (crossingPairWeight α v:ℂ)*(((Real.pi/e₀:ℝ):ℂ)⁻¹*
      ∫ s in Set.Ico 0 (Real.pi/e₀),P (v,s)) =
        (ENNReal.ofReal (crossingPairWeight α v)).toReal •
          ∫ s,P (v,s) ∂normalizedInterval (Real.pi/e₀)
    rw [ENNReal.toReal_ofReal (show 0≤crossingPairWeight α v from Real.exp_nonneg _),
      Complex.real_smul]
    unfold normalizedInterval
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul,Complex.ofReal_inv]

/-- Fubini for the actual regulated physical integral. All factors
are bona fide finite measures; the separately-integrated Gaussian
crossing weight is incorporated as its density. -/
theorem physicalRegulatedReflection_integral (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : HalfModeIndex L α M → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (hQ : ∀ y, halfRawSquare α M (halfModeChart α M b y)=∑ i, a i*y i^2)
    (ac : CrossingModeIndex L α → ℝ) (hac : ∀ i, 0<ac i)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQc : ∀ y, axialGradientEnergy α (crossingModeChart α c y).val=∑ i, ac i*y i^2)
    (ε e₀ : ℝ) (hε : 0<ε) (he : 0<e₀) (h : NoncompactGaugeConfig L)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W) (CW : ℝ) (hCW : 0≤CW)
    (hWb : ∀ U ∈ unitLinkSpace L, ‖W U‖≤CW)
    (F G : CoulombHalfData L α M→ℂ) (hF : Continuous F) (hG : Continuous G)
    (CF CG : ℝ) (hCF : 0≤CF) (hCG : 0≤CG) (hFb : ∀ x, ‖F x‖≤CF) (hGb : ∀ x, ‖G x‖≤CG) :
    physicalRegulatedReflection α M hL hM c (regulatedHalfMeasure α M hL hM b ε) e₀ h W F G =
      ∫ d, F d.1.1*star (G d.1.2)*
        W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h)) *
        boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d.1.1)
          (halfBoundaryTrace α M hL hM d.1.2) ∂physicalRegulatedMeasure α M hL hM b c ε e₀ := by
  let μ := regulatedHalfMeasure α M hL hM b ε
  let ν := regulatedCrossingPair α c
  let ρ := normalizedInterval (Real.pi/e₀)
  have : IsFiniteMeasure μ := regulatedHalfMeasure_finite α M hL hM a ha b hQ ε hε
  have : IsFiniteMeasure ν := regulatedCrossingPair_finite α ac hac c hQc
  have : IsProbabilityMeasure ρ := normalizedInterval_probability _ (div_pos Real.pi_pos he)
  let K := physicalRegulatedAmplitude α M hL hM e₀ h W F G
  have hK : Continuous K := continuous_physicalRegulatedAmplitude α M hL hM e₀ h W hW F G hF hG
  have hKb : ∀ d, ‖K d‖≤CF*CG*CW :=
    norm_physicalRegulatedAmplitude_le α M hL hM e₀ h W F G CF CG CW hCF hCG hCW hFb hGb hWb
  have hi : Integrable K ((μ.prod μ).prod (ν.prod ρ)) :=
    Integrable.of_bound hK.aestronglyMeasurable _ (Filter.Eventually.of_forall hKb)
  change _ = ∫ d, K d ∂(μ.prod μ).prod (ν.prod ρ)
  rw [integral_prod K hi]
  unfold physicalRegulatedReflection
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    let P (w : (Bool → TransverseZeroMean L α)×ℝ) :=
      W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM (z,w)+h))
    have hP : Continuous P :=
      hW.comp ((continuous_periodicLinks (L := L) e₀).comp
        (((continuous_fullHalfCoulombLinks (L := L) α M hL hM).comp
          (continuous_const.prodMk continuous_id)).add continuous_const))
    have hPI : Integrable P (ν.prod ρ) :=
      Integrable.of_bound hP.aestronglyMeasurable CW (Filter.Eventually.of_forall fun w ↦
        hWb _ (periodicLinks_mem_unitLinkSpace _ _))
    have hinner := physicalCrossingScalar_integral α c e₀ he P hPI
    change F z.1*star (G z.2) *
      (∫ v : Bool → TransverseZeroMean L α,
        (crossingPairWeight α v:ℂ) * (((Real.pi/e₀:ℝ):ℂ)⁻¹ *
          ∫ s in Set.Ico 0 (Real.pi/e₀),P (v,s)) ∂crossingPairHaar α c) *
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM z.1)
        (halfBoundaryTrace α M hL hM z.2) =
      ∫ w,K (z,w) ∂ν.prod ρ
    rw [hinner]
    change _ = ∫ w, (F z.1*star (G z.2)*P w)*
      boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM z.1)
        (halfBoundaryTrace α M hL hM z.2) ∂ν.prod ρ
    rw [integral_mul_const,integral_const_mul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
