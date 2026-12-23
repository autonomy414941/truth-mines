import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubePlaneModulationProbe

noncomputable section
open Set Filter MeasureTheory Complex Asymptotics
open scoped SchwartzMap Topology ContDiff BigOperators OSWForwardTubeSchwartzFeatures
open OSWForwardTubeMaskedExponential OSWForwardTubeMaskedTaylor OSWForwardTubeExponentialTaylor
open OSWForwardTubeSchwartzFeatures OSWForwardTubeAnalyticPairing OSWForwardTubePlaneModulation

namespace OSWForwardTubeMaskedModulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem standardContinuousAdd (V : Type*) [NormedAddCommGroup V] :
    IsTopologicalAddGroup V := inferInstance

/-- Modulation is continuous in the finite weighted jet topology
when the seed lives in a fixed exponentially damped cone patch. -/
def maskedModulation {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖)
    (x : E) : 𝓢(E,ℂ) :=
  maskedExponential hχ (v+planeMode x) ha b
    (fun p hp=>by simpa only [add_apply,Complex.add_re,planeMode_re,add_zero] using hdec p hp)

theorem maskedModulation_eq {χ : E→ℂ} (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖) (x : E) :
    maskedModulation hχ v ha b hdec x=planeModulate x (maskedExponential hχ v ha b hdec) := by
  ext p
  simp only [maskedModulation,maskedExponential_apply,add_apply,Complex.exp_add,planeModulate_apply]
  ring

/-- Algebraic jet map with the fixed Banach norm on its target. -/
def weightedJetLM (k n : ℕ) : 𝓢(E,ℂ)→ₗ[ℂ] BoundedContinuousFunction E (Jet E n) :=
  (LinearMap.proj (R:=ℂ) (⟨(k,n),Finset.mem_singleton_self _⟩ : ↥({(k,n)} : Finset (ℕ×ℕ)))).comp
    (features {(k,n)})

@[simp] theorem weightedJetLM_apply (k n : ℕ) (f : 𝓢(E,ℂ)) :
    weightedJetLM k n f=weightedJet k n f := rfl

theorem weightedJet_norm_le_seminorm (k n : ℕ) (f : 𝓢(E,ℂ)) :
    ‖weightedJet k n f‖≤SchwartzMap.seminorm ℂ k n f := by
  apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2
  intro p
  rw [weightedJet_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg p) k)]
  exact SchwartzMap.le_seminorm ℂ k n f p

set_option backward.isDefEq.respectTransparency false in
theorem continuous_weightedJet_maskedModulation [FiniteDimensional ℝ E] {χ : E→ℂ}
    (hχ : χ.HasTemperateGrowth) (v : E→L[ℝ]ℂ) {a : ℝ} (ha : 0<a) (b : ℝ)
    (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖) (k n : ℕ) :
    Continuous (fun x => weightedJet k n (maskedModulation hχ v ha b hdec x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  letI : IsTopologicalAddGroup (BoundedContinuousFunction E (Jet E n)) :=
    standardContinuousAdd (BoundedContinuousFunction E (Jet E n))
  let W := weightedJetLM (E:=E) k n
  let f := maskedModulation hχ v ha b hdec
  let L : E→L[ℝ] (E→L[ℝ]ℂ) := planeMode
  let J : E→ₗ[ℝ] BoundedContinuousFunction E (Jet E n) :=
    ((W.comp (exponentialVariation (f x))).restrictScalars ℝ).comp L.toLinearMap
  have hJ : Continuous (J:E→BoundedContinuousFunction E (Jet E n)) :=
    LinearMap.continuous_of_finiteDimensional (𝕜:=ℝ) (E:=E)
      (F':=BoundedContinuousFunction E (Jet E n)) J
  let d : E→L[ℝ] BoundedContinuousFunction E (Jet E n) := ⟨J,hJ⟩
  suffices HasFDerivAt (fun z=>W (f z)) d x by exact this.continuousAt
  refine (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜:=ℝ) (E:=E)
    (F:=BoundedContinuousFunction E (Jet E n)) (f:=fun z=>W (f z)) (f':=d) (x:=x)).2 ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hx : ∀ p∈tsupport χ, ((v+L x) p).re≤ b-a*‖p‖ := fun p hp=>by
    simpa only [L,add_apply,Complex.add_re,planeMode_re,add_zero] using hdec p hp
  obtain ⟨C,hC,hR⟩ := maskedRemainder_bound hχ (v+L x) ha b hx k n
  let b' := C*‖L‖^2
  have hg : Tendsto (fun y : E=> b'*‖y‖) (𝓝 0) (𝓝 (0:ℝ)) := by
    simpa using (continuous_norm.tendsto (0:E)).const_mul b'
  have hsmall : ∀ᶠ y : E in 𝓝 0, ‖L y‖≤1 ∧ ‖L y‖≤a/2 := by
    have hc : Tendsto (fun y : E=>‖L y‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simpa using L.continuous.norm.tendsto (0:E)
    have hpos : (0:ℝ)<min 1 (a/2) := lt_min one_pos (by positivity)
    exact (hc.eventually (Iio_mem_nhds hpos)).mono fun _ h=>le_min_iff.mp (le_of_lt h)
  filter_upwards [hsmall,hg.eventually (Iio_mem_nhds hε)] with y hy hεy
  change ‖W (f (x+y))-W (f x)-W (exponentialVariation (f x) (L y))‖≤ε*‖y‖
  let r := f (x+y)-f x-exponentialVariation (f x) (L y)
  have hw : W r=W (f (x+y))-W (f x)-W (exponentialVariation (f x) (L y)) := by
    simp only [r,map_sub]
  rw [←hw]
  have he : (r:E→ℂ)=(fun p=>χ p*exponentialRemainder (v+L x) (L y) p) := by
    funext p
    simp only [r,sub_apply,exponentialVariation_apply,f,maskedModulation,maskedExponential_apply,exponentialRemainder]
    have hsum : v+planeMode (x+y)=(v+L x)+L y := by
      change (v+planeMode (x+y))=(v+planeMode x)+planeMode y
      rw [(planeMode : E→L[ℝ] (E→L[ℝ]ℂ)).map_add]
      abel
    rw [hsum]
    ring
  have hr : SchwartzMap.seminorm ℂ k n r≤C*‖L y‖^2 := by
    refine SchwartzMap.seminorm_le_bound ℂ k n r (mul_nonneg hC (sq_nonneg _)) fun p=>?_
    rw [he]
    exact hR (L y) hy.1 hy.2 p
  calc
    _ ≤ SchwartzMap.seminorm ℂ k n r := weightedJet_norm_le_seminorm k n r
    _ ≤ C*‖L y‖^2 := hr
    _ ≤ C*(‖L‖*‖y‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm y) _) hC
    _ = (b'*‖y‖)*‖y‖ := by dsimp [b']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hεy) (norm_nonneg _)

section Integrability
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.HasTemperateGrowth]

private theorem integrable_shifted_power_schwartz (f : 𝓢(E,ℂ)) (n : ℕ) :
    Integrable (fun x=> (1+‖x‖)^n*‖f x‖) μ := by
  have h (j : ℕ) : Integrable (fun x=>(n.choose j:ℝ)*(‖x‖^j*‖f x‖)) μ :=
    (f.integrable_pow_mul μ j).const_mul _
  apply (integrable_finsetSum' (Finset.range (n+1)) (fun j _=>h j)).congr
  filter_upwards with x
  simp only [Finset.sum_apply]
  change (∑ j∈Finset.range (n+1),(n.choose j:ℝ)*(‖x‖^j*‖f x‖))=(1+‖x‖)^n*‖f x‖
  rw [add_comm 1 ‖x‖,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [one_pow,mul_one]
  ring

theorem maskedModulation_integrable_jets {χ : E→ℂ} (hχ : χ.HasTemperateGrowth)
    (v : E→L[ℝ]ℂ) {a : ℝ} (ha : 0<a) (b : ℝ)
    (hdec : ∀ p∈tsupport χ, (v p).re≤b-a*‖p‖)
    (q : 𝓢(E,ℂ)) (k n : ℕ) :
    Integrable (fun x=>weightedJet k n (q x • maskedModulation hχ v ha b hdec x)) μ := by
  obtain ⟨C,hC,h⟩ := planeModulate_weightedJet_bound (maskedExponential hχ v ha b hdec) k n
  have he (x : E) : weightedJet k n (q x • maskedModulation hχ v ha b hdec x) =
        q x • weightedJet k n (maskedModulation hχ v ha b hdec x) :=
    (weightedJetLM (E:=E) k n).map_smul (q x) _
  have hCont : Continuous (fun x : E=>q x • weightedJet k n (maskedModulation hχ v ha b hdec x)) :=
    q.continuous.smul (continuous_weightedJet_maskedModulation hχ v ha b hdec k n)
  refine Integrable.mono' (β:=BoundedContinuousFunction E (Jet E n))
    (f:=fun x=>weightedJet k n (q x • maskedModulation hχ v ha b hdec x))
    ((integrable_shifted_power_schwartz (μ:=μ) q n).const_mul C) ?_ ?_
  · simpa only [he] using hCont.aestronglyMeasurable
  · filter_upwards with x
    rw [he,maskedModulation_eq]
    calc
      _ ≤ ‖q x‖*‖weightedJet k n (planeModulate x (maskedExponential hχ v ha b hdec))‖ := by
        let g := weightedJet k n (planeModulate x (maskedExponential hχ v ha b hdec))
        change ‖q x • g‖≤‖q x‖*‖g‖
        apply (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg (q x)) ((norm_nonneg (g (0:E))).trans (g.norm_coe_le_norm 0)))).2
        intro p
        rw [BoundedContinuousFunction.smul_apply]
        exact (norm_smul_le (q x) (g p)).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm p) (norm_nonneg _))
      _ ≤ ‖q x‖*(C*(1+‖x‖)^n) := mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)
      _ = _ := by ring

end Integrability

#print axioms continuous_weightedJet_maskedModulation
#print axioms maskedModulation_integrable_jets
end OSWForwardTubeMaskedModulation
