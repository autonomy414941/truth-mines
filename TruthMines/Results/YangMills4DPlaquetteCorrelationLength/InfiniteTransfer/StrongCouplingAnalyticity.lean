module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Vitali
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Pressure
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StrongCoupling

/-! # Analyticity of the infinite-volume Wilson local expectations

Every continuous function of finitely many actual links has a
complex-analytic strong-coupling thermodynamic limit on one common
disk, independent of its finite support and of the gauge rank.
This uses the exact marked Haar polymer expansion and compact
Cauchy coefficient theorem in Core, and the already verified
Dobrushin weak convergence of the *same* periodic Wilson real laws.
The full directed net of positive rectangular periods is used.
No continuum or weak-coupling statement is asserted.

Classical reference: K. Osterwalder and E. Seiler,
*Gauge field theories on a lattice*, Ann. Phys. 110 (1978), 440--471,
doi:10.1016/0003-4916(78)90039-8.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset Metric Filter MeasureTheory
open scoped Topology NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

variable {N : ℕ}

/-- A common nonzero complex disk for the genuine local-observable
thermodynamic limit. -/
def localAnalyticRadius : ℝ≥0 :=
  ⟨sourceRadius/2, (div_pos sourceRadius_pos (by norm_num)).le⟩

theorem localAnalyticRadius_pos : 0<localAnalyticRadius := by
  exact_mod_cast div_pos sourceRadius_pos (by norm_num : (0:ℝ)<2)

private theorem localAnalyticRadius_lt_source : (localAnalyticRadius:ℝ)<sourceRadius := by
  change sourceRadius/2<sourceRadius
  linarith [sourceRadius_pos]

private theorem sourceRadius_le_small : sourceRadius≤1/1000 := by
  have hρ : strongCouplingRadius≤1/(1684*Real.exp 2) := min_le_right _ _
  have he : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
  have hden : (1684:ℝ)≤1684*Real.exp 2 := by linarith
  have hmax := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1684) hden
  unfold sourceRadius
  linarith

private theorem localAnalytic_dobrushin (β : ℝ) (hβ₀ : 0≤β) (hβ : β<(localAnalyticRadius:ℝ)) :
    18*Real.tanh β<1 := by
  have hb := hβ.trans (localAnalyticRadius_lt_source.trans_le sourceRadius_le_small)
  have hExp := Real.abs_exp_sub_one_le (x:=2*β) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hExp₂ := (abs_le.mp hExp).2
  have hE : Real.exp β*Real.exp β≤1+4*β := by
    rw [←Real.exp_add,show β+β=2*β by ring]
    rw [abs_of_nonneg (by positivity : 0≤2*β)] at hExp₂
    linarith
  rw [Real.tanh_eq,Real.exp_neg,←mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  have he := Real.exp_pos β
  field_simp
  nlinarith

/-- The actual finite-torus local Gibbs expectation at complex
coupling, evaluated after the native periodic lift. -/
def periodicComplexLocalExpectation (N : ℕ) (L : Fin 4→ℕ) [∀ i,NeZero (L i)]
    (β : ℂ) (f : InfiniteGaugeConfig N→ℂ) : ℂ :=
  complexWilsonExpectationAt N β (Finset.univ : Finset (Plaquette4D L)) (f ∘ periodicLiftConfig)

private def linkProjection (L : Fin 4→ℕ) (e : LinkZ4) : Link4D L :=
  (periodicLiftSite L e.1,e.2)

private theorem dependsOn_periodicLift {L : Fin 4→ℕ} {S : Finset LinkZ4}
    {f : InfiniteGaugeConfig N→ℂ} (hS : DependsOn f (S : Set LinkZ4)) :
    DependsOn (f ∘ periodicLiftConfig (L:=L)) (S.image (linkProjection L) : Set (Link4D L)) := by
  intro U V h
  apply hS
  intro e he
  exact h _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

theorem periodicComplexLocalExpectation_real {L : Fin 4→ℕ} [∀ i,NeZero (L i)] (β : ℝ)
    {f : InfiniteGaugeConfig N→ℂ} (hf : Continuous f) :
    periodicComplexLocalExpectation N L (β:ℂ) f=
      ∫ ω,f ω ∂(wilsonPeriodicProbMeasure N L β : Measure (InfiniteGaugeConfig N)) := by
  rw [periodicComplexLocalExpectation,complexWilsonExpectationAt_real_univ,integral_wilsonMeasure_complex,
    integral_periodic_complex β hf]
  rfl

/-- Weak convergence of the already verified real strong-coupling
probabilities along the full positive-period directed net. -/
theorem tendsto_wilsonPeriodicProbMeasure_net {β : ℝ} (hβ₀ : 0≤β) (hsmall : 18*Real.tanh β<1)
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ) :
    Tendsto (fun n : Fin 4→ℕ=>wilsonPeriodicProbMeasure N (positivePeriods n) β) atTop (𝓝 μ) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  refine tendsto_wilsonPeriodicProbMeasure hβ₀ hsmall hμ
    (fun k i=>positivePeriods_neZero (u k) i) (fun ν=>?_ )
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.tendsto_atTop.mp hu (fun _=>b)] with k hk
  exact (hk ν).trans (Nat.le_succ _)

private theorem tendsto_realLocal_directed {β : ℝ} (hβ₀ : 0≤β) (hsmall : 18*Real.tanh β<1)
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    {f : InfiniteGaugeConfig N→ℂ} (hf : Continuous f) :
    Tendsto (fun n : Fin 4→ℕ=>periodicComplexLocalExpectation N (positivePeriods n) (β:ℂ) f)
      atTop (𝓝 (∫ ω,f ω ∂(μ : Measure (InfiniteGaugeConfig N)))) := by
  let F : BoundedContinuousFunction (InfiniteGaugeConfig N) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_wilsonPeriodicProbMeasure_net hβ₀ hsmall hμ) F
  have hEq (n : Fin 4→ℕ) :
      (∫ ω,F ω ∂(wilsonPeriodicProbMeasure N (positivePeriods n) β : Measure (InfiniteGaugeConfig N)))=
      periodicComplexLocalExpectation N (positivePeriods n) (β:ℂ) f :=
    (periodicComplexLocalExpectation_real β hf).symm
  exact h.congr' (Eventually.of_forall hEq)

private def realLocalValue (N : ℕ) (f : InfiniteGaugeConfig N→ℂ) (β : ℝ) : ℂ :=
  if h : 0≤β ∧ 18*Real.tanh β<1 then
    ∫ ω,f ω ∂((Classical.choose (existsUnique_evenTimePeriodicLimit N h.1 h.2).exists :
      ProbabilityMeasure (InfiniteGaugeConfig N)) : Measure (InfiniteGaugeConfig N))
  else 0

private theorem tendsto_realLocalValue (N : ℕ) {f : InfiniteGaugeConfig N→ℂ} (hf : Continuous f)
    (β : ℝ) (hβ₀ : 0≤β) (hβ : β<(localAnalyticRadius:ℝ)) :
    Tendsto (fun n : Fin 4→ℕ=>periodicComplexLocalExpectation N (positivePeriods n) (β:ℂ) f)
      atTop (𝓝 (realLocalValue N f β)) := by
  have hsmall := localAnalytic_dobrushin β hβ₀ hβ
  let hμ := (existsUnique_evenTimePeriodicLimit N hβ₀ hsmall).exists
  rw [realLocalValue,dif_pos ⟨hβ₀,hsmall⟩]
  exact tendsto_realLocal_directed hβ₀ hsmall (Classical.choose_spec hμ) hf

/-- **Classical strong-coupling analyticity of all finite-link
continuous Wilson observables.** For each such actual infinite
lattice observable, the complex finite-volume expectations converge
uniformly on every smaller closed disk along *all* positive
rectangular periods independently tending to infinity. The
holomorphic limit agrees on the physically nonnegative real segment
(including free coupling) with the unique original infinite-volume
Wilson Gibbs law.

This does not assert a continuum limit or a physical mass gap. -/
theorem wilson_local_analytic_thermodynamic_limit (N : ℕ) (hN : 1≤N)
    {f : InfiniteGaugeConfig N→ℂ} (hf : Continuous f)
    (S : Finset LinkZ4) (hS : DependsOn f (S : Set LinkZ4)) :
    ∃ g : ℂ→ℂ, AnalyticOnNhd ℂ g (ball 0 (localAnalyticRadius:ℝ)) ∧
      (∀ s : ℝ,0≤s→s<(localAnalyticRadius:ℝ)→
        TendstoUniformlyOn (fun n : Fin 4→ℕ=>fun β=>
          periodicComplexLocalExpectation N (positivePeriods n) β f) g atTop (closedBall 0 s)) ∧
      (∀ β : ℝ,0≤β→β<(localAnalyticRadius:ℝ)→
        ∀ μ : ProbabilityMeasure (InfiniteGaugeConfig N), IsEvenTimePeriodicLimit N β μ→
          g (β:ℂ)=∫ ω,f ω ∂(μ : Measure (InfiniteGaugeConfig N))) := by
  obtain ⟨M,hM⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (InfiniteGaugeConfig N))).exists_bound_of_continuousOn
      hf.continuousOn
  let M₀ := max M 0
  have hM₀ : 0≤M₀ := le_max_right _ _
  have hSup (ω : InfiniteGaugeConfig N) : ‖f ω‖≤M₀ := (hM ω (Set.mem_univ _)).trans (le_max_left _ _)
  let C := M₀*Real.exp (12*(S.card:ℝ))
  have hC : 0≤C := by positivity
  let F (n : Fin 4→ℕ) (β : ℂ) := periodicComplexLocalExpectation N (positivePeriods n) β f
  have hDiff (n : Fin 4→ℕ) : DifferentiableOn ℂ (F n) (closedBall 0 (localAnalyticRadius:ℝ)) :=
    (differentiableOn_complexWilsonExpectationAt hN _ (hf.comp continuous_periodicLiftConfig)).mono
      (fun z hz=>mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt
        (localAnalyticRadius_lt_source.trans_le sourceRadius_le_strongCouplingRadius)))
  have hBound (n : Fin 4→ℕ) (z : ℂ) (hz : z∈closedBall 0 (localAnalyticRadius:ℝ)) :
      ‖F n z‖≤C := by
    let L := positivePeriods n
    have hβ : ‖z‖≤sourceRadius := (mem_closedBall_zero_iff.mp hz).trans localAnalyticRadius_lt_source.le
    have hh := norm_complexWilsonExpectationAt_le hN z hβ (Finset.univ : Finset (Plaquette4D L))
      (hf.comp continuous_periodicLiftConfig) (dependsOn_periodicLift (L:=L) hS) M₀ hM₀
      (fun U=>hSup (periodicLiftConfig U))
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_left _ hM₀
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_image_le) (by norm_num)
  obtain ⟨g,hg,_,hU⟩ := exists_vitali_limit (l:=(atTop : Filter (Fin 4→ℕ))) F
    localAnalyticRadius localAnalyticRadius_pos C hC hDiff hBound (realLocalValue N f)
    (fun β h₀ hβ=>tendsto_realLocalValue N hf β h₀.le hβ)
  refine ⟨g,hg.analyticOnNhd isOpen_ball,hU,fun β h₀ hβ μ hμ=>?_⟩
  have hLimit := (hU β h₀ hβ).tendsto_at (show (β:ℂ)∈closedBall 0 β by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀])
  exact tendsto_nhds_unique hLimit (tendsto_realLocal_directed h₀
    (localAnalytic_dobrushin β h₀ hβ) hμ hf)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
