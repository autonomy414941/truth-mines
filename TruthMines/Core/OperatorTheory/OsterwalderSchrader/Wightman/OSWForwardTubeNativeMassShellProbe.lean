import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMassShellGeometryProbe

noncomputable section
open Set Filter MeasureTheory Complex FourierTransform
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators InnerProductSpace ENNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWPointJetsComplex BorchersSchwartzProbe WightmanLightConeProbe WightmanTemporalSliceProbe
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWForwardTubeCoreSpec

namespace OSWForwardTubeMassRegion

/-- Parameter-preserving version of the actual time/space Fourier slice;
the positive-energy version is the special case μ = 0. -/
theorem threshold_from_timeSlices {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : Box E→ℂ} (hf : Continuous f) (C μ : ℝ) (hC : ∀ z,‖f z‖≤C)
    (hs : ∀ (x : E) (g : 𝓢(ℝ,ℂ)),(∀ p,μ≤p→g p=0)→
      (∫ t : ℝ,(𝓕 g) t*f (pack t x))=0)
    (q : 𝓢(Box E,ℂ)) (hq : ∀ z : Box E,μ≤z.fst→q z=0) :
    (∫ z : Box E,(𝓕 q) z*f z)=0 := by
  let K : Box E→ℂ := fun z=>(𝓕 q) z*f z
  have hK : Integrable K :=
    (𝓕 q).integrable.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hKp : Integrable (fun p : ℝ × E=>K (pack p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    simpa only [pack,Measure.volume_eq_prod,Function.comp_def] using
      (WithLp.volume_preserving_toLp (U:=ℝ) (V:=E)).integrable_comp_of_integrable hK
  change (∫ z,K z)=0
  calc
    _ = ∫ p : ℝ × E,K (pack p.1 p.2) := by
      simpa only [pack] using ((WithLp.volume_preserving_toLp (U:=ℝ) (V:=E)).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding K).symm
    _ = ∫ x : E,∫ t : ℝ,K (pack t x) := integral_prod_symm _ hKp
    _ = 0 := by
      have h0 (x : E) : (∫ t : ℝ,K (pack t x))=0 := by
        let g := 𝓕⁻ (timeSlice x (𝓕 q))
        have hg (p : ℝ) (hp : μ≤p) : g p=0 := by
          have H := congrFun (actual_sliceMomentum q x) p
          change g p=WightmanTemporalSliceProbe.sliceMomentum q x p at H
          rw [H]
          have e (y : E) : q (pack p y)=0 := hq (pack p y) hp
          simp [WightmanTemporalSliceProbe.sliceMomentum,e]
        have HG := hs x g hg
        simpa only [g,fourier_fourierInv_eq,timeSlice_apply,K] using HG
      simp [h0]

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev TS := Box Space

private def physicalSlotsLinear : TS≃ₗ[ℝ]Euclidean4 where
  toFun z := point z.fst (fun i=>z.snd i)
  invFun w := pack (w 0) (WithLp.toLp 2 (sp w))
  left_inv _ := rfl
  right_inv w := point_decompose w
  map_add' x y := by ext i; exact Fin.cases rfl (fun _=>rfl) i
  map_smul' c x := by ext i; exact Fin.cases rfl (fun _=>rfl) i

private def physicalSlots : TS≃ₗᵢ[ℝ]Euclidean4 where
  toLinearEquiv := physicalSlotsLinear
  norm_map' := (physicalSlotsLinear.toLinearMap.isometryOfInner (fun x y=>by
    rw [PiLp.inner_apply,WithLp.prod_inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]; rfl)).norm_map

private theorem physicalSlots_timeSpace_add (t : ℝ) (x : Space) :
    physicalSlots (pack t x)=timeVector t+physicalSlots (pack 0 x) := by
  ext j
  refine Fin.cases ?_ (fun j=>?_) j
  · change t=t+0; simp
  · change x j=0+x j; simp

private theorem translation_add_mass (x y : Euclidean4) :
    realTranslation (x+y)=realTranslation x*realTranslation y := by
  apply Subtype.ext
  exact AffineEquiv.constVAdd_add ℝ _ x y

private theorem unitary_preserves_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H≃ₗᵢ[ℂ]H)
    {Ω : H} (hΩ : U Ω=Ω) (x : vacuumOrthogonal Ω) :
    U x∈vacuumOrthogonal Ω := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  calc
    inner ℂ Ω (U x)=inner ℂ (U Ω) (U x) := by rw [hΩ]
    _ = inner ℂ Ω (x:H) := U.inner_map_map _ _
    _ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property

private theorem translationCoeff_reparam_mass {W : ScalarFamily}
    (h : PositiveWightman W) (hW : WInvariant W) (g : ProperPoincare)
    (x y : H h) :
    translationCoeff h hW x y ∘ (affineLinear (g:Affine4):Euclidean4→Euclidean4)=
      translationCoeff h hW ((poincareU h hW g).symm x) ((poincareU h hW g).symm y) := by
  funext t
  let U := poincareU h hW g
  have hProd : g*realTranslation t=realTranslation (affineLinear (g:Affine4) t)*g := by
    apply Subtype.ext
    apply AffineEquiv.ext
    intro w
    exact (g:Affine4).map_vadd w t
  have e := congrArg (fun p=>poincareU h hW p (U.symm y)) hProd
  rw [poincareU_mul,poincareU_mul] at e
  change U (poincareU h hW (realTranslation t) (U.symm y))=
    poincareU h hW (realTranslation (affineLinear (g:Affine4) t)) (U (U.symm y)) at e
  rw [U.apply_symm_apply] at e
  change inner ℂ x (poincareU h hW (realTranslation (affineLinear (g:Affine4) t)) y)=
    inner ℂ (U.symm x) (poincareU h hW (realTranslation t) (U.symm y))
  rw [←e]
  simpa only [U.apply_symm_apply] using
    U.inner_map_map (U.symm x) (poincareU h hW (realTranslation t) (U.symm y))

private theorem nativeTemporal_to_jointEnergy {W : ScalarFamily}
    (h : PositiveWightman W) (hW : WInvariant W) {m : ℝ}
    (hg0 : ∀ (u v : vacuumOrthogonal (Omega h : H h)) (g : 𝓢(ℝ,ℂ)),
      (∀ p : ℝ,m≤2*Real.pi*p→g p=0)→
      (∫ t : ℝ,(𝓕 g) t*inner ℂ (u:H h) (poincareU h hW (realTranslation (timeVector t)) v))=0)
    (u v : vacuumOrthogonal (Omega h : H h)) :
    VanishesOutside (translationCoeff h hW u v) (energyHalfSpace (m/(2*Real.pi)) id) := by
  intro q hq
  let f := translationCoeff h hW u v
  let pull := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ physicalSlots.toContinuousLinearEquiv q
  have hPull (z : TS) : (𝓕 pull) z=(𝓕 q) (physicalSlots z) :=
    Real.fourier_comp_linearIsometry physicalSlots (q:Euclidean4→ℂ) z
  have hcont : Continuous f :=
    (innerSL ℂ (u:H h)).continuous.comp (realTranslations_stronglyContinuous h hW v)
  have hB (X : Euclidean4) : ‖f X‖≤‖(u:H h)‖*‖(v:H h)‖ :=
    (norm_inner_le_norm (u:H h) _).trans_eq
      (congrArg (‖(u:H h)‖ * ·) ((poincareU h hW (realTranslation X)).norm_map v))
  have hQ (z : TS) (hz : m/(2*Real.pi)≤z.fst) : pull z=0 := by
    change q (physicalSlots z)=0
    apply image_eq_zero_of_notMem_tsupport
    intro H
    exact (hq H) hz
  have hs (x : Space) (g : 𝓢(ℝ,ℂ)) (hg : ∀ p : ℝ,m/(2*Real.pi)≤p→g p=0) :
      (∫ t : ℝ,(𝓕 g) t*(f ∘ physicalSlots) (pack t x))=0 := by
    let P := realTranslation (physicalSlots (pack 0 x))
    let U := poincareU h hW P
    let w : vacuumOrthogonal (Omega h : H h) :=
      ⟨U v,unitary_preserves_orthogonal U (poincare_vacuum h hW P) v⟩
    have hm (p : ℝ) (hp : m≤2*Real.pi*p) : g p=0 := by
      apply hg
      apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
      simpa only [mul_comm p] using hp
    have e (t : ℝ) : (f ∘ physicalSlots) (pack t x)=
        inner ℂ (u:H h) (poincareU h hW (realTranslation (timeVector t)) w) := by
      change inner ℂ (u:H h) (poincareU h hW (realTranslation (physicalSlots (pack t x))) v)=_
      rw [physicalSlots_timeSpace_add,translation_add_mass,poincareU_mul]
    simpa only [e] using hg0 u w g hm
  have H := threshold_from_timeSlices (hcont.comp physicalSlots.continuous) _ _ (fun z=>hB _) hs pull hQ
  simp_rw [hPull,Function.comp_apply] at H
  exact (physicalSlots.measurePreserving.integral_comp physicalSlots.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun X=>(𝓕 q) X*f X)).symm.trans H

/-- The same positive OS decay rate is a full invariant relativistic
mass threshold of the reconstructed nonvacuum spectral measures, not
only a zero-spatial-momentum energy bound. -/
theorem native_nonvacuum_massRegion_of_energy {W : ScalarFamily} {m : ℝ} (hm : 0<m)
    (hE : NativeNonvacuumEnergyLowerBound W m) :
    ∃ (hPos : PositiveWightman W) (hInv : WInvariant W),
      ∀ u v : vacuumOrthogonal (Omega hPos : H hPos),
      Distribution.dsupport (fun q : ST=>(𝓕 (embeddedCoeff (translationCoeff hPos hInv u v)
        (translationCoeff_memLp hPos hInv u v))) q)⊆forwardMassRegion (m/(2*Real.pi)) := by
  obtain ⟨h,hW,hTime⟩ := hE
  refine ⟨h,hW,fun u v=>?_⟩
  have hμ : 0<m/(2*Real.pi) := by positivity
  refine forwardMassRegion_of_energy_in_frames hμ _ _ (nativeTemporal_to_jointEnergy h hW hTime u v) ?_
  intro e he r hr
  let b := properBoost e he r hr
  let U := poincareU h hW b
  have hΩ : U.symm (Omega h : H h)=(Omega h : H h) := by
    apply U.injective
    rw [U.apply_symm_apply]
    exact (poincare_vacuum h hW b).symm
  let a : vacuumOrthogonal (Omega h : H h) := ⟨U.symm u,unitary_preserves_orthogonal U.symm hΩ u⟩
  let d : vacuumOrthogonal (Omega h : H h) := ⟨U.symm v,unitary_preserves_orthogonal U.symm hΩ v⟩
  have e₀ := translationCoeff_reparam_mass h hW b (u:H h) (v:H h)
  change translationCoeff h hW (u:H h) (v:H h) ∘ (boost e he r hr.ne' : Euclidean4→Euclidean4)=
    translationCoeff h hW (a:H h) (d:H h) at e₀
  rw [e₀]
  exact nativeTemporal_to_jointEnergy h hW hTime a d

open OSWConstructedWickPair

/-- Support lies in the entire closed massive region, not on a
one-particle hyperboloid or necessarily at a spectral edge. -/
def NativeNonvacuumMassRegionBound {W : ScalarFamily} (hW : ScalarWightmanAxioms W) (m : ℝ) : Prop :=
  ∀ u v : vacuumOrthogonal (Omega hW.positive : H hW.positive),
    Distribution.dsupport (fun q : ST=>(𝓕 (embeddedCoeff (translationCoeff hW.positive hW.covariance u v)
      (translationCoeff_memLp hW.positive hW.covariance u v))) q) ⊆ forwardMassRegion (m/(2*Real.pi))

theorem nativeMassRegionBound_of_energy {W : ScalarFamily} (hW : ScalarWightmanAxioms W)
    {m : ℝ} (hm : 0 < m) (hE : NativeNonvacuumEnergyLowerBound W m) :
    NativeNonvacuumMassRegionBound hW m := by
  obtain ⟨_,_,hMass⟩ := native_nonvacuum_massRegion_of_energy hm hE
  exact hMass

theorem corrected_OSII_scalar_Wightman_inherits_OS_massRegion {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) {m : ℝ} (hm : 0<m)
    (hNorm : ‖vacuumRestriction (intrinsicT h.reflectedTimeData 1)
      (intrinsicVacuum h.reflectedTimeData)‖≤Real.exp (-m)) :
    ∃ (W : ScalarFamily) (hW : ScalarWightmanAxioms W), ConstructedWickPair F W ∧
      (∀ V : ScalarTestAssignment, RawFullWickPair F V → V=scalarTestValues W) ∧
      NativeNonvacuumMassRegionBound hW m := by
  obtain ⟨W,hR,hP,hU,hE⟩ := corrected_OSII_scalar_Wightman_of_timeOne_bound h hm.le hNorm
  exact ⟨W,hR,hP,hU,nativeMassRegionBound_of_energy hR hm hE⟩

#print axioms native_nonvacuum_massRegion_of_energy
#print axioms corrected_OSII_scalar_Wightman_inherits_OS_massRegion
end OSWForwardTubeMassRegion
