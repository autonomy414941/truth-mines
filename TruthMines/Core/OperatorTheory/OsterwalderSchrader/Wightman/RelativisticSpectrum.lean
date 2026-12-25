module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.SuffixRegulator

/-!
# Full relativistic suffix spectrum of the Wick boundary

The four-dimensional suffix regulator excludes strictly negative
time-momentum packets at each independent positive cutoff. The
genuine joint distributional limit retains that exclusion. Poincare
covariance and the actual determinant-one symmetric Lorentz boosts
then exclude the whole exterior of the true Minkowski forward cone.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

local notation "E4" => Euclidean4

private theorem suffixGrowth_bound (m n r : ℕ) (f : Test (m+n)) (a : E4) :
    osGrowthNorm r (suffixTranslation m n a f)≤
      (1+(m+n:ℕ))^r*osGrowthNorm r f*(1+‖a‖)^r := by
  refine (osGrowthNorm_translate_le r f (Fin.append (0:Fin m→E4) (fun _ : Fin n=>a))).trans ?_
  have hN := suffix_shift_norm m n a
  calc
    _ ≤ ((1+(m+n:ℕ):ℝ)^r*(1+‖a‖)^r)*osGrowthNorm r f := by
      gcongr
      exact osGrowthNorm_nonneg r f
    _ = _ := by ring

/-- Exclusion of a compact negative time-momentum packet passes along
the full independent joint cutoff filter, not an iterated limit. -/
theorem suffix_negative_time_positive_blocks {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W) (p q : ℕ) (f : Test (p+1+(q+1)))
    (g : 𝓢(E4,ℂ)) (hg : HasCompactSupport (g:E4→ℂ))
    (δ : ℝ) (hδ : 0<δ) (hneg : ∀ a∈tsupport (g:E4→ℂ), a 0≤-δ) :
    ∫ a,W (p+1+(q+1)) (suffixTranslation (p+1) (q+1) a f)*(𝓕 g) a=0 := by
  obtain ⟨A,B,hA,hB,hGrowth⟩ := absolute_uniform_growth F
  let k := p+1+q
  let r := (k+1)*(2*F.order+5)
  let C := A*Real.exp (B*((k+1:ℕ):ℝ)^2)*(1+(k+1:ℕ))^r*osGrowthNorm r f
  let G (a : E4) := C*((1+‖a‖)^r*‖(𝓕 g) a‖)
  have hC : 0≤C := by dsimp [C]; positivity [osGrowthNorm_nonneg r f,zero_le_one.trans hA]
  have hGI : Integrable G := (weightedSchwartz_integrable r (𝓕 g)).const_mul C
  let P (s : Fin k→ℝ) (a : E4) :=
    absolutePair F k s (suffixTranslation (p+1) (q+1) a f)*(𝓕 g) a
  let l := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  haveI := positiveCutoffs_neBot k
  have hMeas : ∀ᶠ s in l, AEStronglyMeasurable (P s) volume := by
    filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k)] with s hs
    exact ((suffix_pair_continuous F p q f s hs).mul (𝓕 g).continuous).aestronglyMeasurable
  have hBd : ∀ᶠ s in l, ∀ᵐ a : E4 ∂volume, ‖P s a‖≤G a := by
    filter_upwards [smallCutoff_eventually k] with s hs
    apply Eventually.of_forall
    intro a
    have h := hGrowth k (suffixTranslation (p+1) (q+1) a f) s hs
    rw [←absolutePair_eq] at h
    have hi : 0≤A*Real.exp (B*((k+1:ℕ):ℝ)^2) :=
      mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le
    have h' := h.trans (mul_le_mul_of_nonneg_left (suffixGrowth_bound (p+1) (q+1) r f a) hi)
    change ‖absolutePair F k s (suffixTranslation (p+1) (q+1) a f)*(𝓕 g) a‖≤G a
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans_eq (by dsimp [G,C,k]; ring)
  have hLim : ∀ᵐ a : E4 ∂volume, Tendsto (fun s=>P s a) l
      (𝓝 (W (k+1) (suffixTranslation (p+1) (q+1) a f)*(𝓕 g) a)) :=
    Eventually.of_forall fun a=>(hW.cutoff_limit k (suffixTranslation (p+1) (q+1) a f)).mul_const ((𝓕 g) a)
  have ht := tendsto_integral_filter_of_dominated_convergence G hMeas hBd hGI hLim
  have hz : ∀ᶠ s in l, (∫ a,P s a)=0 := by
    filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k)] with s hs
    exact suffix_negative_at_cutoff F p q f s hs g hg δ hδ hneg
  exact tendsto_nhds_unique ht ((tendsto_const_nhds (x:=(0:ℂ))).congr' (hz.mono fun _ h=>h.symm))

private theorem suffix_empty_last (m : ℕ) (a : E4) (f : Test m) :
    suffixTranslation m 0 a f=f := by
  ext x
  rw [suffixTranslation,SchwartzMap.compSubConstCLM_apply]
  apply congrArg f
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change x (Fin.castAdd 0 j)-Fin.append (0:Fin m→E4) (fun _ : Fin 0=>a) (Fin.castAdd 0 j)=x (Fin.castAdd 0 j)
    rw [Fin.append_left]
    simp
  · intro j
    exact Fin.elim0 j

private theorem suffix_empty_first (n : ℕ) (a : E4) (f : Test (0+n)) :
    suffixTranslation 0 n a f=
      actTest (Poincare.translate a) (0+n) f := by
  ext x
  rw [suffixTranslation,SchwartzMap.compSubConstCLM_apply,actTest_apply]
  apply congrArg f
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact Fin.elim0 j
  · intro j
    have he : Fin.append (0:Fin 0→E4) (fun _ : Fin n=>a) (Fin.natAdd 0 j)=a := Fin.append_right _ _ _
    simp [Poincare.translate,Poincare.inverse_apply,Lorentz.identity]
    change Fin.append (![]:Fin 0→E4) (fun _ : Fin n=>a) (Fin.cast (Nat.zero_add n).symm j)=a
    rw [show (![]:Fin 0→E4)=(0:Fin 0→E4) from Subsingleton.elim _ _,
      show Fin.cast (Nat.zero_add n).symm j=Fin.natAdd 0 j from Fin.ext (by simp)]
    exact he

private theorem integral_fourier_at_zero (g : 𝓢(E4,ℂ)) : (∫ a,(𝓕 g) a)=g 0 := by
  have he : (𝓕⁻ (𝓕 g : 𝓢(E4,ℂ)) : 𝓢(E4,ℂ))=g := FourierTransform.fourierInv_fourier_eq g
  have hh := congrArg (fun g : 𝓢(E4,ℂ)=>(g:E4→ℂ)) he
  change ((𝓕⁻ (𝓕 g : 𝓢(E4,ℂ)) : 𝓢(E4,ℂ)):E4→ℂ)=(g:E4→ℂ) at hh
  rw [SchwartzMap.fourierInv_coe] at hh
  have h := congrFun hh 0
  rw [Real.fourierInv_eq'] at h
  simpa using h

private theorem suffix_negative_time {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f)
    (m n : ℕ) (f : Test (m+n)) (g : 𝓢(E4,ℂ)) (hg : HasCompactSupport (g:E4→ℂ))
    (δ : ℝ) (hδ : 0<δ) (hneg : ∀ a∈tsupport (g:E4→ℂ), a 0≤-δ) :
    ∫ a,W (m+n) (suffixTranslation m n a f)*(𝓕 g) a=0 := by
  have hg0 : g 0=0 := image_eq_zero_of_notMem_tsupport (fun ha=>by
    have hn := hneg 0 ha
    change 0≤-δ at hn
    linarith)
  cases n with
  | zero =>
    simp_rw [suffix_empty_last]
    rw [integral_const_mul,integral_fourier_at_zero,hg0,mul_zero]
  | succ q =>
    cases m with
    | zero =>
      simp_rw [suffix_empty_first,hCov]
      rw [integral_const_mul,integral_fourier_at_zero,hg0,mul_zero]
    | succ p =>
      exact suffix_negative_time_positive_blocks hW p q f g hg δ hδ hneg

private theorem suffix_coefficient_covariance (W : DistributionFamily)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f)
    (m n : ℕ) (f : Test (m+n)) (L : Lorentz) (a : E4) :
    W (m+n) (suffixTranslation m n a f)=
      W (m+n) (suffixTranslation m n (L.linear a) (actTest ⟨L,0⟩ (m+n) f)) := by
  rw [←hCov ⟨L,0⟩ (m+n) (suffixTranslation m n a f)]
  congr 1
  ext x
  rw [actTest_apply,suffixTranslation,SchwartzMap.compSubConstCLM_apply,
    suffixTranslation,SchwartzMap.compSubConstCLM_apply,actTest_apply]
  apply congrArg f
  funext i
  simp only [Poincare.inverse_apply,sub_zero,Pi.sub_apply,map_sub]
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Fin.append_left]
  · intro j
    simp [Fin.append_right]

private theorem lorentz_measurePreserving (L : Lorentz) :
    MeasurePreserving L.linear volume volume := by
  refine ⟨L.linear.continuous.measurable,?_⟩
  change Measure.map (L.linear.toLinearMap : E4→E4) volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [L.proper]; exact one_ne_zero),
    L.proper,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

private theorem fourier_lorentz_reparam (L : Lorentz)
    (hS : ∀ x y,inner ℝ (L.linear x) y=inner ℝ x (L.linear y))
    (g : 𝓢(E4,ℂ)) (t : E4) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.linear.symm g)) t=(𝓕 g) (L.linear t) := by
  change 𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.linear.symm g:𝓢(E4,ℂ)):E4→ℂ) t=
    𝓕 (g:E4→ℂ) (L.linear t)
  rw [Real.fourier_eq',Real.fourier_eq']
  let Q (x : E4) := Complex.exp (↑(-2*Real.pi*inner ℝ x t)*I) • g (L.linear.symm x)
  calc
    _ = ∫ x,Q x := rfl
    _ = ∫ x,Q (L.linear x) := ((lorentz_measurePreserving L).integral_comp
      L.linear.toHomeomorph.toMeasurableEquiv.measurableEmbedding Q).symm
    _ = _ := by simp only [Q,hS,L.linear.symm_apply_apply]

/-- Exclusion of each strictly negative boosted time-momentum
halfspace for the actual four-dimensional suffix coefficient. -/
theorem suffix_negative_lorentz_frame {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f)
    (m n : ℕ) (f : Test (m+n)) (L : Lorentz)
    (hS : ∀ x y,inner ℝ (L.linear x) y=inner ℝ x (L.linear y))
    (g : 𝓢(E4,ℂ)) (hg : HasCompactSupport (g:E4→ℂ))
    (δ : ℝ) (hδ : 0<δ) (hneg : ∀ a∈tsupport (g:E4→ℂ), L.linear a 0≤-δ) :
    ∫ a,W (m+n) (suffixTranslation m n a f)*(𝓕 g) a=0 := by
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.linear.symm g
  let f' := actTest ⟨L.inverse,0⟩ (m+n) f
  have hsup : tsupport (ψ:E4→ℂ)=L.linear.symm.toHomeomorph ⁻¹' tsupport (g:E4→ℂ) := by
    change tsupport ((g:E4→ℂ) ∘ L.linear.symm.toHomeomorph)=_
    rw [tsupport_comp_eq_preimage]
  have hψ : HasCompactSupport (ψ:E4→ℂ) := by
    change IsCompact (tsupport (ψ:E4→ℂ))
    rw [hsup]
    exact L.linear.symm.toHomeomorph.isCompact_preimage.mpr hg
  have hn (p : E4) (hp : p∈tsupport (ψ:E4→ℂ)) : p 0≤-δ := by
    rw [hsup] at hp
    simpa only [L.linear.apply_symm_apply] using hneg (L.linear.symm p) hp
  have hz := suffix_negative_time hW hCov m n f' ψ hψ δ hδ hn
  have he (t : E4) :
      W (m+n) (suffixTranslation m n t f')=W (m+n) (suffixTranslation m n (L.linear t) f) := by
    have h := suffix_coefficient_covariance W hCov m n f L.inverse (L.linear t)
    simpa only [Lorentz.inverse,ContinuousLinearEquiv.symm_apply_apply,f'] using h.symm
  have hZ' : (∫ a,W (m+n) (suffixTranslation m n (L.linear a) f)*(𝓕 g) (L.linear a))=0 := by
    rw [←hz]
    apply integral_congr_ae
    filter_upwards with a
    rw [he,fourier_lorentz_reparam L hS g a]
  exact (lorentz_measurePreserving L).integral_comp
    L.linear.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun a=>W (m+n) (suffixTranslation m n a f)*(𝓕 g) a) ▸ hZ'

/-- The actual Fourier pairing of a suffix-translation coefficient
defines a tempered distribution on the real four-dimensional momentum
space. Polynomial growth is controlled in the original OS norm. -/
theorem suffix_fourier_distribution {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W) (m n : ℕ) (f : Test (m+n)) :
    ∃ D : 𝓢'(E4,ℂ), ∀ g : 𝓢(E4,ℂ),
      D g=∫ a,W (m+n) (suffixTranslation m n a f)*(𝓕 g) a := by
  obtain ⟨r,A,B,hr,hA,hB,hGrowth⟩ := hW.linear_order
  let d := (m+n)*r
  let C : ℝ := A*Real.exp (B*((m+n:ℕ):ℝ)^2)*(1+(m+n:ℕ))^d*osGrowthNorm d f
  let c (a : E4) := W (m+n) (suffixTranslation m n a f)
  have hC : 0≤C := by dsimp [C]; positivity [osGrowthNorm_nonneg d f]
  have hBnd (a : E4) : ‖c a‖≤C*(1+‖a‖)^d := by
    refine (hGrowth (m+n) (suffixTranslation m n a f)).trans ?_
    refine (mul_le_mul_of_nonneg_left (suffixGrowth_bound m n d f a) (by positivity : 0≤A*Real.exp (B*((m+n:ℕ):ℝ)^2))).trans_eq ?_
    dsimp [C,d]
    ring
  let J (g : 𝓢(E4,ℂ)) := ∫ a,c a*(𝓕 g) a
  have hAdd (g h : 𝓢(E4,ℂ)) : J (g+h)=J g+J h := by
    have he : (𝓕 (g+h) : 𝓢(E4,ℂ))=𝓕 g+𝓕 h :=
      map_add (SchwartzMap.fourierTransformCLM ℂ) g h
    unfold J
    rw [he]
    simp only [add_apply,mul_add]
    exact integral_add (suffix_spectrum_pairing_integrable W m n f g)
      (suffix_spectrum_pairing_integrable W m n f h)
  have hSmul (z : ℂ) (g : 𝓢(E4,ℂ)) : J (z•g)=z•J g := by
    have he : (𝓕 (z•g) : 𝓢(E4,ℂ))=z•𝓕 g :=
      map_smul (SchwartzMap.fourierTransformCLM ℂ) z g
    unfold J
    rw [he,←integral_smul]
    apply integral_congr_ae
    filter_upwards with a
    change c a*(z*(𝓕 g) a)=z*(c a*(𝓕 g) a)
    ring
  let L : 𝓢(E4,ℂ)→ₗ[ℂ]ℂ := ⟨⟨J,hAdd⟩,hSmul⟩
  obtain ⟨b,hbc,hb0,hb⟩ := weightedSchwartzL1_continuous_bound d (E:=E4)
  have hD (g : 𝓢(E4,ℂ)) : ‖L g‖≤C*b (𝓕 g) := by
    have hi := (weightedSchwartz_integrable d (𝓕 g)).const_mul C
    calc
      _ ≤ ∫ a,‖c a*(𝓕 g) a‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ a,C*((1+‖a‖)^d*‖(𝓕 g) a‖) := by
        apply integral_mono (suffix_spectrum_pairing_integrable W m n f g).norm hi
        intro a
        change ‖c a*(𝓕 g) a‖≤C*((1+‖a‖)^d*‖(𝓕 g) a‖)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hBnd a) (norm_nonneg _)).trans_eq (by ring)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hb _) hC
  have hLim : Tendsto (fun g=>‖L g‖) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero (fun _=>norm_nonneg _) hD
    have hc : Continuous (fun g : 𝓢(E4,ℂ)=>C*b (𝓕 g)) :=
      continuous_const.mul (hbc.comp (SchwartzMap.fourierTransformCLM ℂ).continuous)
    simpa [hb0] using hc.tendsto (0:𝓢(E4,ℂ))
  have hL : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hLim
  exact ⟨⟨L,hL⟩,fun _=>rfl⟩

/-- All four components of the total momentum of every suffix satisfy
the genuine closed forward-cone spectrum condition. -/
theorem wick_full_spectrum {F : TimeTubeFamily} {W : DistributionFamily}
    (hW : FourierLaplaceBoundary F W)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f) :
    DistributionSpectrum W := by
  classical
  intro m n f g hs
  obtain ⟨D,hD⟩ := suffix_fourier_distribution hW m n f
  rw [←hD]
  refine continuous_zero_on_of_compact D D.continuous forwardConeᶜ ?_ g hs
  intro q hq hqs
  let I := {L : Lorentz // ∀ x y,inner ℝ (L.linear x) y=inner ℝ x (L.linear y)}
  let U (i : I) := {p : E4 | i.val.linear p 0<0}
  have hUo (i : I) : IsOpen (U i) :=
    isOpen_lt ((EuclideanSpace.proj 0).continuous.comp i.val.linear.continuous) continuous_const
  have hcover : tsupport (q:E4→ℂ)⊆⋃ i:I,U i := by
    intro p hp
    obtain ⟨L,hS,hpL⟩ := Lorentz.separate_forwardCone (hqs hp)
    exact mem_iUnion.mpr ⟨⟨L,hS⟩,hpL⟩
  obtain ⟨s,hs⟩ := hq.elim_finite_subcover U hUo hcover
  let L (i : s) : E4→L[ℝ]ℝ := (EuclideanSpace.proj 0).comp i.val.val.linear.toContinuousLinearMap
  refine compact_linear_halfspaces_vanishing L D ?_ q hq ?_
  · intro i z hz δ hδ hneg
    rw [hD]
    exact suffix_negative_lorentz_frame hW hCov m n f i.val.val i.val.property z hz δ hδ hneg
  · intro p hp
    rcases mem_iUnion.mp (hs hp) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨his,hp'⟩
    exact ⟨⟨i,his⟩,hp'⟩

/-- The relativistic boundary stage of the scalar
Osterwalder–Schrader continuation: one and only one genuine joint
tempered boundary has the full Poincare covariance and four-dimensional
suffix spectrum. The prior Euclidean-to-tube construction and the
remaining positivity/locality/cluster steps are separate. -/
theorem relativistic_time_tube_boundary (F : TimeTubeFamily) (S : Family PUnit)
    (h : EuclideanTrace F S) :
    ∃! W : DistributionFamily, FourierLaplaceBoundary F W ∧
      (∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f) ∧
      DistributionSpectrum W := by
  obtain ⟨W,hW,hUnique⟩ := tempered_time_tube_boundary F
  have hCov := wick_poincare_covariance h hW
  exact ⟨W,⟨hW,hCov,wick_full_spectrum hW hCov⟩,fun W' hW'=>hUnique W' hW'.1⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
