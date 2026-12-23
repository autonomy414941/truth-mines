import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCompactTransportTestProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeFullRayProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualAbsoluteBoundaryLegacy

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWActualTemporalBoundary OSWForwardTubeCompactTransportTest

namespace OSWForwardTubeTestedTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parameter derivative of a pairing with a moving Schwartz
test. The family of linear functionals is controlled by one
continuous local seminorm majorant. -/
theorem moving_pair_hasDerivAt (J : ℝ→𝓢(E,ℂ)→ₗ[ℂ]ℂ) (g : ℝ→𝓢(E,ℂ))
    (g' : 𝓢(E,ℂ)) {t : ℝ} {D : ℂ}
    (hfix : HasDerivAt (fun t=>J t (g 0)) D t)
    (hcont : ContinuousAt (fun s=>J s g') t)
    (hmajor : ∃ b : 𝓢(E,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧ ∀ᶠ s in 𝓝 t,∀ f, ‖J s f‖≤b f)
    (hrem : Tendsto (fun h : ℝ=>(h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')) (𝓝 0) (𝓝 0)) :
    HasDerivAt (fun s=>J s (g (s-t))) (D+J t g') t := by
  obtain ⟨b,hb,hb₀,hjb⟩ := hmajor
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let l := 𝓝[≠] (0:ℝ)
  let U (h : ℝ) := (h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')
  have hshift : Tendsto (fun h : ℝ=>t+h) l (𝓝 t) := by
    have hc : Continuous (fun h : ℝ=>t+h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun h=>J (t+h) (U h)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hB : Tendsto (fun h=>b (U h)) l (𝓝 0) := by
      rw [←hb₀]
      exact (hb.tendsto 0).comp (hrem.mono_left nhdsWithin_le_nhds)
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ((hshift.eventually hjb).mono fun h hJ=>hJ _) hB
  have hs : Tendsto (fun h=>J (t+h) g') l (𝓝 (J t g')) := hcont.tendsto.comp hshift
  have h0 := hfix.tendsto_slope_zero
  have hsum : Tendsto (fun h : ℝ => h⁻¹ • (J (t+h) (g 0)-J t (g 0))+
      J (t+h) g'+J (t+h) (U h)) l (𝓝 (D+J t g')) := by
    simpa only [add_zero] using (h0.add hs).add hu
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0} : Set ℝ)ᶜ)] with h hh
  have hn : h≠0 := by simpa using hh
  simp only [slope,add_sub_cancel_left,sub_self,Pi.add_apply,Complex.real_smul]
  have h1 : J (t+h) (U h) =
      (h:ℂ)⁻¹*(J (t+h) (g h)-J (t+h) (g 0)-(h:ℂ)*J (t+h) g') := by
    simp [U,smul_eq_mul]
  rw [h1]
  have hn' : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn
  push_cast
  field_simp [hn']
  ring

section Ambient
variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [(volume:Measure E).IsAddHaarMeasure]

/-- The actual integrated temporal cutoffs, linear in the full
ambient test. The auxiliary value at nonpositive cutoffs is never used. -/
def rayTestedLinear {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i) (t : ℝ) :
    𝓢(E,ℂ)→ₗ[ℂ]ℂ := by
  classical
  by_cases ht : 0<t
  · have e : rayCutoff 0 v (t:ℂ)∈positiveProductTube k := by
      intro i
      simpa [rayCutoff,Complex.mul_re] using mul_pos ht (hv i)
    exact {
      toFun := fun f=>ambientTestedPairing K G f (rayCutoff 0 v (t:ℂ))
      map_add' := fun f g=>by
        unfold ambientTestedPairing
        simp only [add_apply,mul_add]
        exact integral_add (ambient_Wick_pair_integrable K G f e) (ambient_Wick_pair_integrable K G g e)
      map_smul' := fun c f=>by
        unfold ambientTestedPairing
        simp only [smul_apply,smul_eq_mul]
        have e1 (x : E) : ambientRegulatedValue K G (rayCutoff 0 v (t:ℂ)) x*(c*f x)=
            c*(ambientRegulatedValue K G (rayCutoff 0 v (t:ℂ)) x*f x) := by ring
        simp_rw [e1,integral_const_mul,RingHom.id_apply] }
  · exact 0

theorem rayTestedLinear_apply {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t)
    (f : 𝓢(E,ℂ)) :
    rayTestedLinear K G v hv t f=ambientTestedPairing K G f (rayCutoff 0 v (t:ℂ)) := by
  simp [rayTestedLinear,ht]

theorem rayTestedLinear_hasDerivAt {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t)
    (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s=>rayTestedLinear K G v hv s f)
      (I*rayTestedLinear K G v hv t (ambientGradient (G.lift v) f)) t := by
  have e : rayCutoff 0 v (t:ℂ)∈positiveProductTube k := by
    intro i
    simpa [rayCutoff,Complex.mul_re] using mul_pos ht (hv i)
  rw [rayTestedLinear_apply K G v hv ht]
  have h := ambient_derivative K G 0 v f t e
  have hPos : ∀ᶠ s : ℝ in 𝓝 t, 0<s := Ioi_mem_nhds ht
  exact h.congr_of_eventuallyEq (hPos.mono fun s hs=>rayTestedLinear_apply K G v hv hs f)

theorem rayTestedLinear_locally_bounded {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t) :
    ∃ b : 𝓢(E,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧
      ∀ᶠ s in 𝓝 t,∀ f, ‖rayTestedLinear K G v hv s f‖≤b f := by
  have e : rayCutoff 0 v (t:ℂ)∈positiveProductTube k := by
    intro i
    simpa [rayCutoff,Complex.mul_re] using mul_pos ht (hv i)
  obtain ⟨N,A,hA,hg⟩ := ambient_ray_local_weight_bound K G 0 v e
  obtain ⟨b,hb,hb₀,hb'⟩ := ambient_weightedSchwartzL1_continuous_bound (E:=E) N
  refine ⟨fun f=>A*b f,continuous_const.mul hb,by simp [hb₀],?_⟩
  filter_upwards [hg,Ioi_mem_nhds ht] with s hs hs₀ f
  have e' : rayCutoff 0 v (s:ℂ)∈positiveProductTube k := by
    intro i
    simpa [rayCutoff,Complex.mul_re] using mul_pos hs₀ (hv i)
  rw [rayTestedLinear_apply K G v hv hs₀]
  let P (x : E) := ambientRegulatedValue K G (rayCutoff 0 v (s:ℂ)) x*f x
  change ‖∫ x,P x‖≤_
  have hi : Integrable P := ambient_Wick_pair_integrable K G f e'
  have hbnd (x : E) : ‖P x‖≤A*((1+‖x‖)^N*‖f x‖) := by
    simp only [P,norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
    ((ambient_schwartz_integrable_polyweight N f).const_mul A) (Eventually.of_forall hbnd)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb' f) hA

end Ambient

#print axioms moving_pair_hasDerivAt
#print axioms rayTestedLinear_hasDerivAt
#print axioms rayTestedLinear_locally_bounded
end OSWForwardTubeTestedTransport
