/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalReflectionLimit
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionEstimateLimits

/-!
# The reflection estimates on the original restricted Coulomb measure

The model inputs are the exact two-cut determinant kernel identity
and its strict-half block restriction, already proved for the
actual Wilson and staggered matrices. No reflection inequality is
assumed. Both estimates follow by maintaining the common positive
regulator normalization and passing to the original harmonic box.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory Filter
open scoped Topology ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_add_harmonic (A : NoncompactGaugeConfig L) (c : Fin 4→ℝ) :
    torusPlaquetteConfigZ4 (A+harmonicEmbedding L c)=torusPlaquetteConfigZ4 A := by
  funext x μ ν
  unfold torusPlaquetteConfigZ4
  rw [fieldStrength_add]
  change _ + fieldStrength (fun p : Link4D L ↦ c p.2) _ _ _ = _
  rw [fieldStrength_harmonic,add_zero]

/-- A finite-volume Coulomb partition with an external shift of the
actual compact fermion link weight. -/
def coulombShiftedFermionIntegral (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ)
    (W : (Link4D L→ℂ)→ℂ) (h : NoncompactGaugeConfig L) : ℂ :=
  ∫ B, W (periodicLinks e₀ (B.val+h)) ∂coulombMaxwellMeasure α M hL hM b c e₀

theorem coulombReflectionEstimates (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : HalfModeIndex L α M → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (hQ : ∀ y, halfRawSquare α M (halfModeChart α M b y)=∑ i, a i*y i^2)
    (ac : CrossingModeIndex L α → ℝ) (hac : ∀ i, 0<ac i)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQc : ∀ y, axialGradientEnergy α (crossingModeChart α c y).val=∑ i, ac i*y i^2)
    (e₀ : ℝ) (he : 0<e₀)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W) (CW : ℝ) (hCW : 0≤CW)
    (hWb : ∀ U∈unitLinkSpace L, ‖W U‖≤CW)
    (hpoly : ∀ A, (fun θ ↦ W (transverseAngleLinks α e₀ A θ)) ∈ harmonicPolynomialSpace)
    (hper : ∀ A i θ, W (transverseAngleLinks α e₀ A (θ+transverseAngleShift i (2*Real.pi/(L i.val:ℝ)))) =
      W (transverseAngleLinks α e₀ A θ))
    (A : (Link4D L→ℂ)→Matrix ι ι ℂ) (hA : Continuous A)
    (hApos : ∀ U V, (∀ p, AxisPosLink α M p → U p=V p) → A U=A V)
    (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι→Bool)
    (freq : ι → (Bool→TransverseZeroMean L α) →ₗ[ℝ] ℝ)
    (hkernel : ∀ (μ : Measure (CoulombHalfData L α M)) (h : NoncompactGaugeConfig L),
      (∀ p, AxisCrossingLink α M p → h p=0) → ∀ F G,
      physicalRegulatedReflection α M hL hM c μ e₀ h W F G =
        actualRegulatedHalfPairing α M hL hM c μ e₀ h (axisReflectReal α h) A
          N r cut leftEnabled rightEnabled freq F G) :
    (∀ h : NoncompactGaugeConfig L, (∀ p, AxisCrossingLink α M p → h p=0) →
      ‖coulombShiftedFermionIntegral α M hL hM b c e₀ W h‖^2 ≤
        (coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M true h)).re *
        (coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M false h)).re) ∧
    (∀ supp : Finset SiteZ4, ∀ Φ : PlaquetteConfigZ4→ℂ, IsPositiveHalfCylinderZ4 α supp Φ →
      (∀ x∈supp, x α<(M:ℤ)) →
        let J := ∫ B, Φ (torusPlaquetteConfigZ4 B.val)*
          star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 B.val))) *
          W (periodicLinks e₀ B.val) ∂coulombMaxwellMeasure α M hL hM b c e₀
        0≤J.re ∧ J.im=0) := by
  classical
  obtain ⟨k,l,hk,hl,hlim⟩ := physicalRegulatedReflection_tendsto_original α M hL hM a ha b hQ ac hac c hQc e₀ he
  let s (n : ℕ) := k*commonHarmonicMass (L := L) α n
  have hs (n : ℕ) : 0<s n := mul_pos hk (commonHarmonicMass_pos α n)
  let μ (n : ℕ) := regulatedHalfMeasure α M hL hM b (((n+1:ℕ):ℝ)⁻¹)
  have (n : ℕ) : IsFiniteMeasure (μ n) := regulatedHalfMeasure_finite α M hL hM a ha b hQ _ (by positivity)
  have hconst (h : NoncompactGaugeConfig L) :
      Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹ *
        physicalRegulatedReflection α M hL hM c (μ n) e₀ h W (fun _ ↦ 1) (fun _ ↦ 1))
        atTop (𝓝 ((l:ℂ)⁻¹*coulombShiftedFermionIntegral α M hL hM b c e₀ W h)) := by
    have h := hlim h W hW CW hCW hWb hpoly hper (fun _ ↦ 1) continuous_const 1
      zero_le_one (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ ↦ 1) (fun _ ↦ 1)
      continuous_const continuous_const 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    simpa [s,μ,coulombShiftedFermionIntegral] using h
  constructor
  · intro h hh
    let P n := physicalRegulatedReflection α M hL hM c (μ n) e₀ h W (fun _ ↦ 1) (fun _ ↦ 1)
    let X n := physicalRegulatedReflection α M hL hM c (μ n) e₀ (reflectionFold α M true h) W
      (fun _ ↦ 1) (fun _ ↦ 1)
    let Y n := physicalRegulatedReflection α M hL hM c (μ n) e₀ (reflectionFold α M false h) W
      (fun _ ↦ 1) (fun _ ↦ 1)
    have hCS (n : ℕ) : ‖P n‖^2≤(X n).re*(Y n).re := by
      unfold P X Y
      rw [hkernel _ h hh,hkernel _ _ (reflectionFold_crossing α M true h),
        hkernel _ _ (reflectionFold_crossing α M false h)]
      rw [actualRegulatedHalfPairing_fold α M hL hM c (μ n) e₀ h A hApos,
        actualRegulatedHalfPairing_fold α M hL hM c (μ n) e₀ h A hApos]
      simp only [ite_true,ite_false,Bool.false_eq_true]
      exact (actualRegulatedHalfPairing_CS α M hL hM ac hac c hQc N r cut leftEnabled rightEnabled freq
        (μ n) e₀ h (axisReflectReal α h) A hA _ _ continuous_const continuous_const 1 1 zero_le_one zero_le_one
        (fun _ ↦ by simp) (fun _ ↦ by simp)).2
    have hCSlim := normalized_reflection_CS_tendsto s hs P X Y hCS _ _ _
      (hconst h) (hconst (reflectionFold α M true h)) (hconst (reflectionFold α M false h))
    simp only [← Complex.ofReal_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hl.le),
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hCSlim
    have heq : 0<l⁻¹^2 := sq_pos_of_pos (inv_pos.mpr hl)
    have heq' : l⁻¹^2 * ‖coulombShiftedFermionIntegral α M hL hM b c e₀ W h‖^2 ≤
      l⁻¹^2*((coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M true h)).re*
        (coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M false h)).re) := by
      convert hCSlim using 1 <;> ring
    exact le_of_mul_le_mul_left heq' heq
  · intro supp Φ hΦ hupper
    let F := positiveHalfCylinderAmplitude α M hL hM Φ
    obtain ⟨hF,CF,hCF,hFb⟩ := positiveHalfCylinderAmplitude_continuous_bounded (L := L) α M hL hM supp Φ hΦ
    let O (A : NoncompactGaugeConfig L) := Φ (torusPlaquetteConfigZ4 A) *
      star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A)))
    have hO : Continuous O := by
      unfold O
      have hR : Continuous (reflectPlaquetteConfigZ4 α) := by
        apply continuous_pi
        intro x
        apply continuous_pi
        intro μ
        apply continuous_pi
        intro ν
        unfold reflectPlaquetteConfigZ4
        fun_prop
      exact (hΦ.2.1.comp continuous_torusPlaquetteConfigZ4).mul
        (continuous_star.comp (hΦ.2.1.comp (hR.comp continuous_torusPlaquetteConfigZ4)))
    obtain ⟨C,hC⟩ := hΦ.2.2.1
    have hC0 : 0≤C := (norm_nonneg _).trans (hC 0)
    have hOb A : ‖O A‖≤C*C := by
      unfold O
      rw [norm_mul,norm_star]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
    have hOh (A : NoncompactGaugeConfig L) c : O (A+harmonicEmbedding L c)=O A := by
      unfold O
      rw [torusPlaquetteConfigZ4_add_harmonic]
    have hFO (d : CoulombHalfProduct L α M) : O (fullHalfCoulombLinks α M hL hM d)=F d.1.1*star (F d.1.2) := by
      unfold O F
      rw [positiveHalfCylinderAmplitude_eq α M hL hM supp Φ hΦ hupper,
        reflectedHalfCylinderAmplitude_eq α M hL hM supp Φ hΦ hupper]
    let P n := physicalRegulatedReflection α M hL hM c (μ n) e₀ 0 W F F
    have hself (n : ℕ) : 0≤(P n).re ∧ (P n).im=0 := by
      unfold P
      rw [hkernel _ 0 (fun _ _ ↦ rfl)]
      have h0 : axisReflectReal α (0:NoncompactGaugeConfig L)=0 := by
        funext p; unfold axisReflectReal; simp
      rw [h0]
      exact (actualRegulatedHalfPairing_CS α M hL hM ac hac c hQc N r cut leftEnabled rightEnabled freq
        (μ n) e₀ 0 0 A hA F F hF hF CF CF hCF hCF hFb hFb).1
    let J := ∫ B, O B.val * W (periodicLinks e₀ B.val) ∂coulombMaxwellMeasure α M hL hM b c e₀
    have hJ : Tendsto (fun n ↦ ((s n:ℝ):ℂ)⁻¹*P n) atTop (𝓝 ((l:ℂ)⁻¹*J)) := by
      simpa [s,P,μ,J,add_zero] using
        hlim 0 W hW CW hCW hWb hpoly hper O hO (C*C) (mul_nonneg hC0 hC0) hOb hOh
          F F hF hF CF CF hCF hCF hFb hFb hFO
    have h := normalized_reflection_self_tendsto s hs P hself _ hJ
    simp only [← Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero] at h
    exact ⟨nonneg_of_mul_nonneg_right h.1 (inv_pos.mpr hl),
      (mul_eq_zero.mp h.2).resolve_left (inv_ne_zero hl.ne')⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
