/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundarySchwingerFamily
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Reconstruction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneIdentification

/-!
# Target Statement Anchor: 4D Yang–Mills Existence and Mass Gap (Jaffe–Witten, Clay 2000)
Formalizes A. Jaffe and E. Witten, *Quantum Yang–Mills Theory* (Clay, 2000, §6, pp. 6–8) atop
`TruthMines.Core`: `IsCompactSimpleGaugeGroup`, 4D `(G, ρ)`-Wilson measures, continuum OS/Wightman
theories linked by multi-time Laplace–Fourier continuation and 4D Wick/translation intertwining
with mass gap `Δ > 0`, `wilson4D_continuum_os_mass_gap`, and trivial-model exclusions.
-/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.YangMills4DMassGap
open Filter Set MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology NNReal ENNReal SchwartzMap

/-! ## 1. Compact Simple Non-Abelian Gauge Groups & 4D Periodic `(G, ρ)`-Wilson Measure -/
def IsCompactSimpleGaugeGroup (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : Prop :=
  ConnectedSpace G ∧ (∃ g h : G, g * h ≠ h * g) ∧
    (∀ H : Subgroup G, H.Normal → IsClosed (H : Set G) → H = ⊤ ∨ (H : Set G).Finite) ∧
    ∃ (d : ℕ), 2 ≤ d ∧ ∃ ρ : G →* Matrix.unitaryGroup (Fin d) ℂ, Continuous ρ ∧ Function.Injective ρ

section GeneralWilson
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
noncomputable def groupHaar (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
instance instProbGroupHaar : IsProbabilityMeasure (groupHaar G) := ⟨Measure.haarMeasure_self⟩
def plaquetteHolonomyG {G : Type} [Group G] {L : Fin 4 → ℕ} (U : Link4D L → G) (p : Plaquette4D L) : G :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) * (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹
noncomputable def wilsonActionG {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (U : Link4D L → G) : ℝ :=
  β * ∑ p : Plaquette4D L, (1 - ((ρ (plaquetteHolonomyG U p)).1.trace.re) / (d : ℝ))
noncomputable def configHaarG (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (Link4D L → G) := Measure.pi fun _ : Link4D L => groupHaar G
instance instProbConfigHaarG : IsProbabilityMeasure (configHaarG G L) := by unfold configHaarG; infer_instance

noncomputable def partitionFunctionG (β : ℝ) : ℝ :=
  ∫ U : Link4D L → G, Real.exp (-wilsonActionG ρ β U) ∂(configHaarG G L)
noncomputable def wilsonMeasureG (β : ℝ) : Measure (Link4D L → G) :=
  (configHaarG G L).withDensity fun U => ENNReal.ofReal (Real.exp (-wilsonActionG ρ β U) / partitionFunctionG ρ L β)
def periodicLift {G : Type} {L : Fin 4 → ℕ} (U : Link4D L → G) : LinkField G :=
  fun e => U (fun μ => (e.1 μ : ZMod (L μ)), e.2)
noncomputable def periodicWilsonLaw (β : ℝ) : Measure (LinkField G) := (wilsonMeasureG ρ L β).map periodicLift

theorem isProbabilityMeasure_periodicWilsonLaw [SecondCountableTopology G]
    (hρ : Continuous ρ) (β : ℝ) : IsProbabilityMeasure (periodicWilsonLaw ρ L β) := by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  have hcB : Continuous (fun U : Link4D L → G => Real.exp (-wilsonActionG ρ β U)) := by
    unfold wilsonActionG plaquetteHolonomyG
    exact Real.continuous_exp.comp (continuous_const.mul <| continuous_finsetSum _ fun _ _ =>
      continuous_const.sub ((hcT.comp (hρ.comp (by fun_prop))).div_const _)).neg
  have hint := hcB.integrable_of_hasCompactSupport (μ := configHaarG G L) (.of_compactSpace _)
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcB.continuousOn
  have hZ : 0 < partitionFunctionG ρ L β := lt_of_lt_of_le (Real.exp_pos (-wilsonActionG ρ β U₀))
    ((by simp [Measure.real] : ∫ _ : Link4D L → G, Real.exp (-wilsonActionG ρ β U₀)
      ∂(configHaarG G L) = _).symm.le.trans <| integral_mono (integrable_const _) hint fun U => hU₀ (Set.mem_univ U))
  have hw : wilsonMeasureG ρ L β Set.univ = 1 := by
    rw [wilsonMeasureG, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) (ae_of_all _ fun _ => div_nonneg (Real.exp_pos _).le hZ.le),
      integral_div, show ∫ U, Real.exp (-wilsonActionG ρ β U) ∂configHaarG G L = partitionFunctionG ρ L β from rfl,
      div_self hZ.ne', ENNReal.ofReal_one]
  have hLift : Measurable (@periodicLift G L) := (continuous_pi fun _ => continuous_apply _).measurable
  exact ⟨by rw [periodicWilsonLaw, Measure.map_apply hLift MeasurableSet.univ, Set.preimage_univ, hw]⟩
end GeneralWilson

theorem wilsonActionG_sun_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (U : GaugeConfig N L) :
    wilsonActionG (CompactGraph.sunUnitaryInclusion N) β U = wilsonAction β U := rfl

/-! ## 2. Lattice Schwinger Distributions, OS–Wightman Continuation & `YangMills4DMassGapConjecture` -/

noncomputable def latticeCorrelation {G Label : Type} [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure (LinkField G)) (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ}
    (w : Fin n → Label) (x : Fin n → Schwinger.Euclidean4) : ℂ :=
  ∫ u, (∏ j : Fin n, O (w j) (latticeTranslate (fun μ₀ => ⌊x j μ₀ / a⌋) u)) ∂μ

private lemma latticeCorrelation_memLp {G Label : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ} (w : Fin n → Label) :
    MemLp (latticeCorrelation μ O a w) ⊤ volume := by
  have hm : Measurable (fun x : Fin n → Schwinger.Euclidean4 => fun j μ₀ => ⌊x j μ₀ / a⌋) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun μ₀ => Int.measurable_floor.comp
      (((EuclideanSpace.proj μ₀).continuous.comp (continuous_apply j)).measurable.div_const a)
  refine memLp_top_of_bound ((measurable_of_countable (fun z : Fin n → SiteZ4 =>
      ∫ u, (∏ j : Fin n, O (w j) (latticeTranslate (z j) u)) ∂μ)).comp hm).aestronglyMeasurable
    (∏ j : Fin n, ‖O (w j)‖) (ae_of_all _ fun _ => ?_)
  simpa [latticeCorrelation] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ fun _ =>
    (norm_prod _ _).le.trans <| Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm _ _)

@[no_expose] noncomputable def latticeSchwinger {G Label : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) : Schwinger.Family Label := fun _n w =>
  letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩; letI := Schwinger.testVolumeHasTemperateGrowth _n
  Lp.toTemperedDistribution ((latticeCorrelation_memLp μ O a w).toLp (latticeCorrelation μ O a w))

def UniformlyNonCoincident {n : ℕ} (f : Schwinger.Test n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport (f : _ → ℂ), ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖
def OSWightmanLaplaceMatched {n : ℕ} (f g : Schwinger.Test (n + 1)) : Prop :=
  Schwinger.PositiveOrdered f ∧ UniformlyNonCoincident f ∧
    ∀ (E : Fin n → ℝ) (x : Fin (n + 1) → Schwinger.Euclidean4), (∀ r, 0 ≤ E r) → (∀ j, x j 0 = 0) →
      ∫ s : Fin (n + 1) → ℝ, g (fun j => x j + Schwinger.timeVector (s j)) *
        Complex.exp (Complex.I * ((∑ r : Fin n, E r * (s r.succ - s r.castSucc) : ℝ) : ℂ)) =
      ∫ τ : Fin (n + 1) → ℝ, f (fun j => x j + Schwinger.timeVector (τ j)) *
        (Real.exp (-∑ r : Fin n, E r * (τ r.succ - τ r.castSucc)) : ℂ)
noncomputable def spatialShiftWord {L : Type*} (a : Schwinger.Euclidean4) (ha : a 0 = 0)
    (w : Schwinger.PositiveWord L) : Schwinger.PositiveWord L where
  degree := w.degree; labels := w.labels; test := Schwinger.translationTest w.degree (-a) w.test
  future x hx := by
    let e : Fin w.degree → Schwinger.Euclidean4 := fun _ => a
    have he : (Schwinger.translationTest w.degree (-a) w.test : _ → ℂ) = fun y => w.test (y - e) :=
      funext fun y => by rw [Schwinger.translationTest_apply]; rfl
    have hb : ¬ Schwinger.PositiveTimeChamber (x - e) := fun hc => hx
      ⟨fun j => by simpa [e, ha] using hc.1 j, fun {j k} hjk => by simpa [e, ha] using hc.2 hjk⟩
    exact ⟨(congrFun he x).trans (w.future (x - e) hb).1,
      fun k => by rw [he, iteratedFDeriv_comp_sub]; exact (w.future (x - e) hb).2 k⟩
noncomputable def ursell2 (F : Schwinger.Family Unit) (f g : Schwinger.Test 1) : ℂ :=
  F 2 (fun _ => ()) (Schwinger.combineTests f g) - F 1 (fun _ => ()) f * F 1 (fun _ => ()) g
noncomputable def ursell3 (F : Schwinger.Family Unit) (f₀ f₁ f₂ : Schwinger.Test 1) : ℂ :=
  let s1 := F 1 (fun _ => ()); let s2 (a b) := F 2 (fun _ => ()) (Schwinger.combineTests a b)
  F 3 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests f₀ f₁) f₂) -
    s1 f₀ * s2 f₁ f₂ - s1 f₁ * s2 f₀ f₂ - s1 f₂ * s2 f₀ f₁ + 2 * s1 f₀ * s1 f₁ * s1 f₂
noncomputable def ursell4 (F : Schwinger.Family Unit) (f₀ f₁ f₂ f₃ : Schwinger.Test 1) : ℂ :=
  let s1 := F 1 (fun _ => ()); let u2 := ursell2 F; let u3 := ursell3 F
  F 4 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests (Schwinger.combineTests f₀ f₁) f₂) f₃) -
    (s1 f₀ * u3 f₁ f₂ f₃ + s1 f₁ * u3 f₀ f₂ f₃ + s1 f₂ * u3 f₀ f₁ f₃ + s1 f₃ * u3 f₀ f₁ f₂) -
    (u2 f₀ f₁ * u2 f₂ f₃ + u2 f₀ f₂ * u2 f₁ f₃ + u2 f₀ f₃ * u2 f₁ f₂) -
    (s1 f₀ * s1 f₁ * u2 f₂ f₃ + s1 f₀ * s1 f₂ * u2 f₁ f₃ + s1 f₀ * s1 f₃ * u2 f₁ f₂ +
      s1 f₁ * s1 f₂ * u2 f₀ f₃ + s1 f₁ * s1 f₃ * u2 f₀ f₂ + s1 f₂ * s1 f₃ * u2 f₀ f₁) - s1 f₀ * s1 f₁ * s1 f₂ * s1 f₃
def NotWickGaussianOffDiagonal (F : Schwinger.Family Unit) : Prop :=
  (∃ f : Fin 3 → Schwinger.Test 1, (∀ i j, i ≠ j → Disjoint (tsupport (f i : _ → ℂ)) (tsupport (f j : _ → ℂ))) ∧
    ursell3 F (f 0) (f 1) (f 2) ≠ 0) ∨
  (∃ f : Fin 4 → Schwinger.Test 1, (∀ i j, i ≠ j → Disjoint (tsupport (f i : _ → ℂ)) (tsupport (f j : _ → ℂ))) ∧
    ursell4 F (f 0) (f 1) (f 2) (f 3) ≠ 0)
def massiveForwardCone (Δ : ℝ) : Set Schwinger.Euclidean4 :=
  {k | 0 ≤ k 0 ∧ Δ ^ 2 ≤ Wightman.minkowskiSq ((2 * Real.pi) • k)}

def HasYangMills4DMassGapWithRep (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (d : ℕ) (_hd : 2 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) : Prop :=
  ∃ (Δ : ℝ) (L : ℕ → Fin 4 → ℕ) (hL : ∀ k μ, NeZero (L k μ)) (a β rad : ℕ → ℝ)
    (O : ℕ → C(LinkField G, ℂ)) (supp : ℕ → Finset LinkZ4) (F : Schwinger.Family Unit)
    (hOS : Schwinger.ScalarOsterwalderSchrader F) (W : Wightman.DistributionFamily) (dW : Wightman.Axioms W)
    (Φ : FormDomain.PhysicalHilbert (Schwinger.schwingerForm F hOS.reflected) ≃ₗᵢ[ℂ] Wightman.Hilbert (Wightman.positivity dW)),
    let _ := hL; let qOS := FormDomain.quantize (Schwinger.schwingerForm F hOS.reflected)
    let _ : ∀ k, IsProbabilityMeasure (periodicWilsonLaw ρ (L k) (β k)) := fun k => isProbabilityMeasure_periodicWilsonLaw ρ (L k) hρ (β k)
    0 < Δ ∧ (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto β atTop atTop ∧
    (∀ μ : Fin 4, Tendsto (fun k => a k * (L k μ : ℝ)) atTop atTop) ∧ Tendsto rad atTop (𝓝 0) ∧
    (∀ k, GaugeInvariant (O k) ∧ DependsOn (fun u => O k u) (supp k : Set LinkZ4) ∧ ∀ e ∈ supp k, ∀ μ, |(e.1 μ : ℝ)| * a k ≤ rad k) ∧
    (∀ n w (f : Schwinger.Test n), UniformlyNonCoincident f →
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L k) (β k)) (fun _ => O k) (a k) n w f) atTop (𝓝 (F n w f))) ∧
    (∀ (n : ℕ) (f g : Schwinger.Test (n + 1)), OSWightmanLaplaceMatched f g → F (n + 1) (fun _ => ()) f = W (n + 1) g) ∧
    (∃ ψ : vacuumOrthogonal (Schwinger.intrinsicVacuum hOS.timeData), ψ ≠ 0) ∧
    NotWickGaussianOffDiagonal F ∧ NotWickGaussianOffDiagonal (fun n _ => W n) ∧
    (∀ t : ℝ≥0, spectrum ℝ (vacuumRestriction (Schwinger.intrinsicT hOS.timeData t)
      (Schwinger.intrinsicVacuum hOS.timeData)) ⊆ Set.Icc 0 (Real.exp (-Δ * (t : ℝ)))) ∧
    Φ (Schwinger.intrinsicVacuum hOS.timeData) = (Wightman.vacuum (Wightman.positivity dW) : _) ∧
    (∀ (s : ℝ) (x : FormDomain.PhysicalHilbert (Schwinger.schwingerForm F hOS.reflected)),
      Wightman.unitary dW (Wightman.Poincare.translate (Schwinger.timeVector s)) (Φ x) =
        Φ (Wick.evolution (Schwinger.intrinsicT hOS.timeData 1) (Schwinger.intrinsicT_isPositive hOS.timeData 1)
          (Schwinger.intrinsicT_norm hOS.timeData 1) ((-s : ℂ) * Complex.I) x)) ∧
    (∀ (b : Schwinger.Euclidean4) (hb : b 0 = 0) (w : Schwinger.PositiveWord Unit),
      Wightman.unitary dW (Wightman.Poincare.translate b) (Φ (qOS (Finsupp.single w 1))) =
        Φ (qOS (Finsupp.single (spatialShiftWord b hb w) 1))) ∧
    (∀ (g : 𝓢(Schwinger.Euclidean4, ℂ)) (z : vacuumOrthogonal (Wightman.vacuum (Wightman.positivity dW) : _)),
      tsupport (g : Schwinger.Euclidean4 → ℂ) ⊆ (massiveForwardCone Δ)ᶜ → Wightman.spectralIntegral dW g (z : _) = 0)

def YangMills4DMassGapConjecture : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G], IsCompactSimpleGaugeGroup G →
      ∃ (d : ℕ) (hd : 2 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ),
        Function.Injective ρ ∧ HasYangMills4DMassGapWithRep G d hd ρ hρ
def YangMills4DMassGapSUN (N : ℕ) (hN : 2 ≤ N) : Prop :=
  HasYangMills4DMassGapWithRep (SUN N) N hN (CompactGraph.sunUnitaryInclusion N) (CompactGraph.continuous_sunUnitaryInclusion N)
def YangMills4DMassGapSU2 : Prop := YangMills4DMassGapSUN 2 le_rfl
theorem yangMills4DMassGapSU2_of_all_SUN (h : ∀ (N : ℕ) (hN : 2 ≤ N), YangMills4DMassGapSUN N hN) :
    YangMills4DMassGapSU2 := h 2 le_rfl

/-! ## 3. 4D Wilson Lattice Hypothesis → `Core` OS Mass Gap Bridge & Triviality Exclusions -/

theorem wilson4D_continuum_os_mass_gap {Label : Type*} {S : ℕ → Schwinger.Family Label}
    {F : Schwinger.Family Label} (hlim : Schwinger.PointwiseScaleConvergence S atTop F)
    (hEst : Schwinger.ScalarSchwingerScaleEstimates atTop S) (hRP : Schwinger.ReflectionPositiveSchwinger F)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (ha0 : Tendsto a atTop (𝓝 0))
    (measured : ℕ → Schwinger.TestPolynomial Label → ℕ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hconv : ∀ p (t : ℝ≥0), Tendsto (fun k => measured k p ⌊(t : ℝ) / a k⌋₊) atTop
      (𝓝 (PhysicalScaleLimit.connected (Schwinger.intrinsicT (Schwinger.scalar_OS_of_scale_estimates hlim hEst hRP).timeData)
        (Schwinger.intrinsicVacuum (Schwinger.scalar_OS_of_scale_estimates hlim hEst hRP).timeData)
        (FormDomain.quantize (Schwinger.schwingerForm F hRP) p) t)))
    (hdecay : ∀ p, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ n : ℕ, ‖measured k p n‖ ≤ C * Real.exp (-Δ * (a k * (n : ℝ)))) :
    let hOS := Schwinger.scalar_OS_of_scale_estimates hlim hEst hRP
    (∀ t : ℝ≥0, spectrum ℝ (vacuumRestriction (Schwinger.intrinsicT hOS.timeData t)
      (Schwinger.intrinsicVacuum hOS.timeData)) ⊆ Set.Icc 0 (Real.exp (-Δ * (t : ℝ)))) ∧
    (∀ t : ℝ≥0, 0 < t → ‖vacuumRestriction (Schwinger.intrinsicT hOS.timeData t) (Schwinger.intrinsicVacuum hOS.timeData)‖ < 1) := by
  let hOS := Schwinger.scalar_OS_of_scale_estimates hlim hEst hRP
  obtain ⟨h₀, hAdd, hPos, _, hΩunit, hΩ⟩ := Schwinger.intrinsic_time_semigroup_quantization hOS.timeData
  have hGap (t : ℝ≥0) := PhysicalScaleLimit.physical_gap_of_uniform_samples
    (Schwinger.intrinsicT hOS.timeData) h₀ hAdd (fun s => (hPos s).1) (Schwinger.intrinsicVacuum hOS.timeData) hΩunit hΩ
    (FormDomain.quantize (Schwinger.schwingerForm F hRP)) (FormDomain.denseRange_quantize (Schwinger.schwingerForm F hRP))
    a ha ha0 measured Δ hconv hdecay t
  exact ⟨hGap, fun t ht => ((real_spectrum_subset_iff_norm_le _ ((hPos t).1.orthogonalProjectionOnto_comp _)
    (Real.exp_pos _).le).mp (hGap t)).trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hΔ) ht))⟩

theorem not_isCompactSimpleGaugeGroup_of_comm (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : ¬ IsCompactSimpleGaugeGroup G := by
  rintro ⟨_, ⟨g, h, hne⟩, _⟩; exact hne (mul_comm g h)

theorem not_isCompactSimpleGaugeGroup_prod (G₁ G₂ : Type) [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [CompactSpace G₁] [CompactSpace G₂] [T2Space G₁] [T2Space G₂] [Infinite G₁] [Nontrivial G₂] :
    ¬ IsCompactSimpleGaugeGroup (G₁ × G₂) := by
  rintro ⟨_, _, hnorm, _⟩; let H : Subgroup (G₁ × G₂) := MonoidHom.ker (MonoidHom.snd G₁ G₂)
  rcases hnorm H (MonoidHom.normal_ker _) (isClosed_singleton.preimage continuous_snd) with htop | hfin
  · obtain ⟨g₂, hg₂⟩ := exists_ne (1 : G₂); exact hg₂ (show (1, g₂) ∈ H from htop ▸ Subgroup.mem_top _)
  · exact (Set.infinite_univ.image (f := fun g : G₁ => (g, (1 : G₂)))
      fun _ _ _ _ h => congrArg Prod.fst h).not_finite (hfin.subset fun _ ⟨x, _, hx⟩ => hx ▸ (rfl : (x, (1 : G₂)) ∈ H))

theorem gaussianWick_not_interacting (F : Schwinger.Family Unit)
    (μ : Schwinger.Test 1 → ℂ) (C : Schwinger.Test 1 → Schwinger.Test 1 → ℂ)
    (h1 : ∀ f, F 1 (fun _ => ()) f = μ f) (h2 : ∀ f g, F 2 (fun _ => ()) (Schwinger.combineTests f g) = C f g + μ f * μ g)
    (h3 : ∀ a b c, F 3 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests a b) c) =
      μ a * C b c + μ b * C a c + μ c * C a b + μ a * μ b * μ c)
    (h4 : ∀ a b c d, F 4 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests (Schwinger.combineTests a b) c) d) =
      (C a b * C c d + C a c * C b d + C a d * C b c) + (μ a * μ b * C c d + μ a * μ c * C b d + μ a * μ d * C b c +
        μ b * μ c * C a d + μ b * μ d * C a c + μ c * μ d * C a b) + μ a * μ b * μ c * μ d) :
    ¬ NotWickGaussianOffDiagonal F := by
  rintro (⟨f, _, hne⟩ | ⟨f, _, hne⟩)
  · apply hne; unfold ursell3; simp only [h1, h2, h3]; ring
  · apply hne; unfold ursell4 ursell3 ursell2; simp only [h1, h2, h3, h4]; ring

end TruthMines.YangMills4DMassGap
