/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Trace
public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundarySchwingerFamily
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Reconstruction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneIdentification

/-!
# Result Statement: 4D Wilson-Lattice Scaling-Limit Formulation of Yang–Mills Existence and Mass Gap

Formalizes a 4D periodic-torus Wilson-lattice scaling-limit formulation of *Yang–Mills Existence
and Mass Gap* (A. Jaffe and E. Witten, *Quantum Yang–Mills Theory*, Clay Mathematics Institute,
2000, §4, "The Problem", p. 6) directly atop `TruthMines.Core`.

## Clauses Formalized
1. **Compact Simple Non-Abelian Lie Gauge Groups & 4D `(G, ρ)`-Wilson Laws**:
   `IsCompactSimpleGaugeGroup G`, `wilsonActionG`, `wilsonMeasureG`, and `periodicWilsonLaw`
   (matching `Core`'s `wilsonAction` and `wilsonMeasure` definitionally on `SUN N`; positive
   satisfiability witness `IsCompactSimpleGaugeGroup (SUN 2)` and exclusions live in `Witness.lean`).
2. **Asymptotic-Freedom Scaling & Fixed-Stencil Local Curvature Family**:
   `YangMillsScalingTrajectory a β L b₀` (`0 < b₀`, `0 < a_k → 0`, `a_k * L_k(μ) → +∞`, and
   logarithmic running `β_k / log(a_k⁻¹) → b₀`, pinned universally across all `(G, ρ)` in
   `HasYangMills4DMassGapWithRep` via the basis-independent tangent-Lie-algebra predicate
   `IsOneLoopSlopeG ρ b₀` and explicitly on `SUN N` to the exact 1-loop fundamental Wilson
   coefficient `oneLoopSlopeSUN N = 11 * N^2 / (12 * π^2)`) and `FixedStencilCurvatureLimit`
   (`k`-independent finite lattice link stencils `supp : Label → Finset LinkZ4`, `SO(4)`-symmetric
   6-plaquette `Tr F²` scalar channel `l₀`, all 6 oriented spacetime plaquette planes `μ < ν`
   allowing independent multiplicative renormalization `Z₁ k > 0` mixed with `plaquetteScalarRaw`
   at arbitrary `k`-dependent ratio `Z₂ k / Z₁ k`, and off-diagonal `UniformlyNonCoincident`
   convergence of `latticeSchwinger`).
3. **All-Arity OS–Wightman Continuation, Non-Triviality & Reflected-Double Subsequential Mass Gap `Δ > 0`**:
   `ScalarWightmanContinuation` (multi-time `OSWightmanLaplaceMatched` correlation matching + 4D
   Wick/translation unitary intertwining + Minkowski `massiveForwardCone Δ` spectral gap),
   `NotWickGaussianOffDiagonal` on both `F₀` and `W` (excluding elementary and generalized-free
   Gaussian Wick fields via non-vanishing 3-point or 4-point off-diagonal cumulants, though not
   polynomial Wick composites such as `:φ²:` of a Gaussian field), and `HasOSTimeMassGap` enforced
   uniformly with gap `Δ > 0` across every strictly monotone subsequence `φ : ℕ → ℕ` and every
   fixed-stencil gauge-invariant local observable family `(Label', supp', O')` admitting a
   continuum `ScalarOSTimeData` limit `F'` together with joint off-diagonal scaling-limit
   convergence of its site-reflected double `reflectedDoubleObs O'` (`HasReflectedDoubleOffDiagLimit`).
   Joint convergence controls fixed separated tests for both labels and their mixtures.
   The specified continuum pairing uses all original labels. A mixed pairing need not have
   the same limit. Site reflection with floor sampling needs a one-cell translation of the
   temporal test, and convergence for running linear combinations requires justification.
   The odd exclusion tests growth of the renormalized pairing.
   The plane clause fixes the available stencils but does not require six nonzero OS states.
* **Relation to Jaffe–Witten §4**: Compared to Jaffe–Witten §4, this specification is stronger in
  requiring the continuum theory to arise as a scaling limit of 4D periodic-torus Wilson lattice
  gauge theory (for some faithful continuous unitary representation `ρ` with exact universal 1-loop
  logarithmic slope `IsOneLoopSlopeG ρ b₀` in `Claim.yangMills4DMassGap`, and specifically the
  fundamental `SU(2)` Wilson action with 1-loop slope `11 / (3 π²)` in `Claim.yangMills4DMassGapSU2`), and
  narrower in omitting coincident-diagonal contact renormalization beyond `UniformlyNonCoincident`
  lattice convergence, short-distance operator-product-expansion / stress-tensor Ward-identity
  matching, and covariant higher-spin Lorentz Wightman multiplets beyond the scalar sector.
* **Related work**. The Yang–Mills group's November 2026 assessment index
  (`yang-mills-group/submissions`) concerns specific existence submissions. Its assessment
  does not apply to other projects or supply a mass gap. See also the separate finite-mass
  analysis in arXiv:2612.40437 and the conditional gap criteria in arXiv:2612.30552.
  A finite nonvacuum mass and a positive lower bound on every nonvacuum energy
  are different requirements. The exact claims here are the definitions below.
* **Anchor Branch Note**: Both general-`G` and `SU(2)` claims are recorded on this specification
  anchor branch (`0 sorry`, not submitted as a definition-only PR); a proof package targeting
  `SU(2)` alone should expose only the solved claim under `TruthMines/Results/` to satisfy 1-to-1
  `Statement.lean` / `Solution.lean` bijection.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology NNReal ENNReal SchwartzMap

/-! ## 1. Compact Simple Non-Abelian Gauge Groups & 4D Periodic `(G, ρ)`-Wilson Law -/

def IsCompactSimpleGaugeGroup (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] : Prop :=
  ConnectedSpace G ∧ (∃ g h : G, g * h ≠ h * g) ∧
    (∀ H : Subgroup G, H.Normal → IsClosed (H : Set G) → H = ⊤ ∨ (H : Set G).Finite) ∧
    ∃ (d : ℕ), 2 ≤ d ∧ ∃ ρ : G →* Matrix.unitaryGroup (Fin d) ℂ, Continuous ρ ∧ Function.Injective ρ

section GeneralWilson
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
  (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]

noncomputable def groupHaar (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
instance instProbGroupHaar : IsProbabilityMeasure (groupHaar G) := ⟨Measure.haarMeasure_self⟩

def plaquetteHolonomyG {G : Type} [Group G] {L : Fin 4 → ℕ} (U : Link4D L → G) (p : Plaquette4D L) : G :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

noncomputable def wilsonActionG {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (U : Link4D L → G) : ℝ :=
  β * ∑ p : Plaquette4D L, (1 - ((ρ (plaquetteHolonomyG U p)).1.trace.re) / (d : ℝ))

noncomputable def configHaarG (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (Link4D L → G) := Measure.pi fun _ => groupHaar G
instance instProbConfigHaarG : IsProbabilityMeasure (configHaarG G L) := by unfold configHaarG; infer_instance

noncomputable def partitionFunctionG (β : ℝ) : ℝ :=
  ∫ U : Link4D L → G, Real.exp (-wilsonActionG ρ β U) ∂(configHaarG G L)

noncomputable def wilsonMeasureG (β : ℝ) : Measure (Link4D L → G) :=
  (configHaarG G L).withDensity fun U =>
    ENNReal.ofReal (Real.exp (-wilsonActionG ρ β U) / partitionFunctionG ρ L β)

def periodicLift {G : Type} {L : Fin 4 → ℕ} (U : Link4D L → G) : LinkField G :=
  fun e => U (fun μ => (e.1 μ : ZMod (L μ)), e.2)

noncomputable def periodicWilsonLaw (β : ℝ) : Measure (LinkField G) :=
  (wilsonMeasureG ρ L β).map periodicLift

instance instProbPeriodicWilsonLaw [SecondCountableTopology G]
    [hρ : Fact (Continuous ρ)] (β : ℝ) : IsProbabilityMeasure (periodicWilsonLaw ρ L β) := ⟨by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  have hcB : Continuous (fun U : Link4D L → G => Real.exp (-wilsonActionG ρ β U)) := by
    unfold wilsonActionG plaquetteHolonomyG
    exact Real.continuous_exp.comp (continuous_const.mul <| continuous_finsetSum _ fun _ _ =>
      continuous_const.sub ((hcT.comp (hρ.out.comp (by fun_prop))).div_const _)).neg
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
  rw [periodicWilsonLaw, Measure.map_apply hLift MeasurableSet.univ, Set.preimage_univ, hw]⟩
end GeneralWilson

/-! ## 2. Named Scaling, Fixed-Stencil Curvature, OS–Wightman & Mass-Gap Structures -/

noncomputable def latticeCorrelation {G Label : Type} [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure (LinkField G)) (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ}
    (w : Fin n → Label) (x : Fin n → Schwinger.Euclidean4) : ℂ :=
  ∫ u, (∏ j : Fin n, O (w j) (latticeTranslate (fun μ₀ => ⌊x j μ₀ / a⌋) u)) ∂μ

theorem latticeCorrelation_memLp {G Label : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ} (w : Fin n → Label) :
    MemLp (latticeCorrelation μ O a w) ⊤ volume :=
  have hm : Measurable (fun x : Fin n → Schwinger.Euclidean4 => fun j μ₀ => ⌊x j μ₀ / a⌋) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun μ₀ => Int.measurable_floor.comp
      (((EuclideanSpace.proj μ₀).continuous.comp (continuous_apply j)).measurable.div_const a)
  memLp_top_of_bound ((measurable_of_countable (fun z : Fin n → SiteZ4 =>
      ∫ u, (∏ j : Fin n, O (w j) (latticeTranslate (z j) u)) ∂μ)).comp hm).aestronglyMeasurable
    (∏ j : Fin n, ‖O (w j)‖) (ae_of_all _ fun _ => by
      simpa [latticeCorrelation] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ fun _ =>
        (norm_prod _ _).le.trans <| Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm _ _))

noncomputable def latticeSchwinger {G Label : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) : Schwinger.Family Label := fun _n w =>
  letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩; letI := Schwinger.testVolumeHasTemperateGrowth _n
  Lp.toTemperedDistribution ((latticeCorrelation_memLp μ O a w).toLp (latticeCorrelation μ O a w))

def plaquetteHolonomyZ4 {G : Type} [Group G] (u : LinkField G) (x : SiteZ4) (μ ν : Fin 4) : G :=
  u (x, μ) * u (shiftSiteZ4 x μ, ν) * (u (shiftSiteZ4 x ν, μ))⁻¹ * (u (x, ν))⁻¹

noncomputable def plaquettePlaneRaw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν : Fin 4) (u : LinkField G) : ℝ :=
  1 - ((ρ (plaquetteHolonomyZ4 u 0 μ ν)).1.trace.re) / (d : ℝ)

noncomputable def plaquetteScalarRaw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (u : LinkField G) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then plaquettePlaneRaw ρ μ ν u else 0

def UniformlyNonCoincident {n : ℕ} (f : Schwinger.Test n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport (f : _ → ℂ), ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖

/-- Site-hyperplane Euclidean time-reflected and conjugated partner observable
`u ↦ star (O' k l (reflection u))` on `LinkField G` (intertwining with `siteReflectConfig`
under `periodicLift`). -/
def reflectedPartnerObs {G Label' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (O' : ℕ → Label' → C(LinkField G, ℂ)) (k : ℕ) (l : Label') : C(LinkField G, ℂ) where
  toFun u := star (O' k l (reflection u))
  continuous_toFun := continuous_star.comp ((O' k l).continuous.comp continuous_reflection)

/-- Combined `Label' ⊕ Label'` observable family pairing each label `Sum.inl l` (`O' k l`)
with its site-reflected partner `Sum.inr l` (`reflectedPartnerObs O' k l`). With floor
sampling, the negative of a generic time lies in cell `-n-1` when the original lies
in cell `n`. A site-reflected pairing must account for this shift. -/
def reflectedDoubleObs {G Label' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (O' : ℕ → Label' → C(LinkField G, ℂ)) (k : ℕ) : Label' ⊕ Label' → C(LinkField G, ℂ) :=
  Sum.elim (O' k) (reflectedPartnerObs O' k)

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

/-- Exclusion of elementary and generalized-free Gaussian Wick fields via non-vanishing 3-point
or 4-point pairwise-disjoint connected cumulants (`ursell3` or `ursell4`; does not by itself
exclude polynomial Wick composites such as `:φ²:` of a Gaussian field). -/
def NotWickGaussianOffDiagonal (F : Schwinger.Family Unit) : Prop :=
  (∃ f : Fin 3 → Schwinger.Test 1, (∀ i j, i ≠ j → Disjoint (tsupport (f i : _ → ℂ)) (tsupport (f j : _ → ℂ))) ∧
    ursell3 F (f 0) (f 1) (f 2) ≠ 0) ∨
  (∃ f : Fin 4 → Schwinger.Test 1, (∀ i j, i ≠ j → Disjoint (tsupport (f i : _ → ℂ)) (tsupport (f j : _ → ℂ))) ∧
    ursell4 F (f 0) (f 1) (f 2) (f 3) ≠ 0)

def massiveForwardCone (Δ : ℝ) : Set Schwinger.Euclidean4 :=
  {k | 0 ≤ k 0 ∧ Δ ^ 2 ≤ Wightman.minkowskiSq ((2 * Real.pi) • k)}

def HasOSTimeMassGap {Label : Type*} {F : Schwinger.Family Label}
    (hOS : Schwinger.ScalarOSTimeData F) (Δ : ℝ) : Prop :=
  ∀ t : ℝ≥0, spectrum ℝ (vacuumRestriction (Schwinger.intrinsicT hOS t)
    (Schwinger.intrinsicVacuum hOS)) ⊆ Set.Icc 0 (Real.exp (-Δ * (t : ℝ)))

/-- Exact 1-loop asymptotic-freedom slope `β / log(a⁻¹) → 11 N² / (12 π²)` for 4D `SU(N)`
fundamental Wilson lattice gauge theory (`wilsonAction`, where `β = 2 N / g₀²` and
`g₀⁻²(a) ~ (11 N / (24 π²)) log(a⁻¹)`). -/
noncomputable def oneLoopSlopeSUN (N : ℕ) : ℝ :=
  11 * (N : ℝ) ^ 2 / (12 * Real.pi ^ 2)

structure YangMillsScalingTrajectory (a β : ℕ → ℝ) (L : ℕ → Fin 4 → ℕ) (b₀ : ℝ) : Prop where
  slope_pos : 0 < b₀
  neZero : ∀ k μ, NeZero (L k μ)
  mesh_pos : ∀ k, 0 < a k
  mesh_zero : Tendsto a atTop (𝓝 0)
  phys_vol : ∀ μ : Fin 4, Tendsto (fun k => a k * (L k μ : ℝ)) atTop atTop
  asymp_freedom : Tendsto (fun k => β k / Real.log (a k)⁻¹) atTop (𝓝 b₀)

/-- Joint off-diagonal scaling-limit existence of an observable family `O'` together with its
site-reflected partners `reflectedPartnerObs O'` along a subsequence `φ`, extending `F'` on
the `Sum.inl` labels. -/
def HasReflectedDoubleOffDiagLimit {G Label' : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (hρ : Continuous ρ) {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ}
    (hTr : YangMillsScalingTrajectory a β L b₀) (O' : ℕ → Label' → C(LinkField G, ℂ))
    (φ : ℕ → ℕ) (F' : Schwinger.Family Label') : Prop :=
  ∃ F₂ : Schwinger.Family (Label' ⊕ Label'),
    (∀ n w (f : Schwinger.Test n), UniformlyNonCoincident f → F₂ n (Sum.inl ∘ w) f = F' n w f) ∧
    (∀ n (w : Fin n → Label' ⊕ Label') (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (reflectedDoubleObs O' (φ k)) (a (φ k)) n w f) atTop (𝓝 (F₂ n w f)))

structure FixedStencilCurvatureLimit {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ}
    {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀) {Label : Type} (l₀ : Label)
    (O : ℕ → Label → C(LinkField G, ℂ)) (F : Schwinger.Family Label) : Prop where
  fixed_stencil : ∃ supp : Label → Finset LinkZ4, ∀ k l,
    GaugeInvariant (O k l) ∧ DependsOn (fun u => O k l u) (supp l : Set LinkZ4)
  scalar_traceSq : ∃ (Z : ℕ → ℝ) (c : ℕ → ℂ), (∀ k, 0 < Z k) ∧
    ∀ k u, O k l₀ u = (Z k : ℂ) * (plaquetteScalarRaw ρ u : ℂ) - c k
  all_planes : ∀ μ ν : Fin 4, μ < ν → ∃ (l : Label) (Z₁ Z₂ : ℕ → ℝ) (c : ℕ → ℂ),
    (∀ k, 0 < Z₁ k) ∧ ∀ k u,
      O k l u = (Z₁ k : ℂ) * (plaquettePlaneRaw ρ μ ν u : ℂ) +
        (Z₂ k : ℂ) * (plaquetteScalarRaw ρ u : ℂ) - c k
  offDiag_limit : ∀ n w (f : Schwinger.Test n), UniformlyNonCoincident f →
    let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
    Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L k) (β k))
      (O k) (a k) n w f) atTop (𝓝 (F n w f))

structure ScalarWightmanContinuation (F₀ : Schwinger.Family Unit)
    (hOS₀ : Schwinger.ScalarOsterwalderSchrader F₀) (W : Wightman.DistributionFamily)
    (dW : Wightman.Axioms W) (Δ : ℝ)
    (Φ : FormDomain.PhysicalHilbert (Schwinger.schwingerForm F₀ hOS₀.reflected) ≃ₗᵢ[ℂ]
      Wightman.Hilbert (Wightman.positivity dW)) : Prop where
  laplace_match : ∀ (n : ℕ) (f g : Schwinger.Test (n + 1)),
    OSWightmanLaplaceMatched f g → F₀ (n + 1) (fun _ => ()) f = W (n + 1) g
  vacuum_map : Φ (Schwinger.intrinsicVacuum hOS₀.timeData) = (Wightman.vacuum (Wightman.positivity dW) : _)
  time_wick : ∀ (s : ℝ) (x : FormDomain.PhysicalHilbert (Schwinger.schwingerForm F₀ hOS₀.reflected)),
    Wightman.unitary dW (Wightman.Poincare.translate (Schwinger.timeVector s)) (Φ x) =
      Φ (Wick.evolution (Schwinger.intrinsicT hOS₀.timeData 1) (Schwinger.intrinsicT_isPositive hOS₀.timeData 1)
        (Schwinger.intrinsicT_norm hOS₀.timeData 1) ((-s : ℂ) * Complex.I) x)
  space_shift : ∀ (b : Schwinger.Euclidean4) (hb : b 0 = 0) (w : Schwinger.PositiveWord Unit),
    let q₀ := FormDomain.quantize (Schwinger.schwingerForm F₀ hOS₀.reflected)
    Wightman.unitary dW (Wightman.Poincare.translate b) (Φ (q₀ (Finsupp.single w 1))) =
      Φ (q₀ (Finsupp.single (spatialShiftWord b hb w) 1))
  minkowski_gap : ∀ (g : 𝓢(Schwinger.Euclidean4, ℂ))
    (z : vacuumOrthogonal (Wightman.vacuum (Wightman.positivity dW) : _)),
    tsupport (g : Schwinger.Euclidean4 → ℂ) ⊆ (massiveForwardCone Δ)ᶜ →
      Wightman.spectralIntegral dW g (z : _) = 0

def HasYangMills4DMassGapWithSlope (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (d : ℕ) (_hd : 2 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (b₀ : ℝ) : Prop :=
  ∃ (Δ : ℝ) (a β : ℕ → ℝ) (L : ℕ → Fin 4 → ℕ) (hTr : YangMillsScalingTrajectory a β L b₀)
    (Label : Type) (l₀ : Label) (O : ℕ → Label → C(LinkField G, ℂ)) (F : Schwinger.Family Label)
    (_hCurv : FixedStencilCurvatureLimit ρ hρ hTr l₀ O F) (hOSTime : Schwinger.ScalarOSTimeData F)
    (hOS₀ : Schwinger.ScalarOsterwalderSchrader (fun n _ => F n (fun _ => l₀)))
    (W : Wightman.DistributionFamily) (dW : Wightman.Axioms W)
    (Φ : FormDomain.PhysicalHilbert (Schwinger.schwingerForm _ hOS₀.reflected) ≃ₗᵢ[ℂ]
      Wightman.Hilbert (Wightman.positivity dW)),
    0 < Δ ∧ ScalarWightmanContinuation (fun n _ => F n (fun _ => l₀)) hOS₀ W dW Δ Φ ∧
    (∃ ψ : vacuumOrthogonal (Schwinger.intrinsicVacuum hOS₀.timeData), ψ ≠ 0) ∧
    NotWickGaussianOffDiagonal (fun n _ => F n (fun _ => l₀)) ∧
    NotWickGaussianOffDiagonal (fun n _ => W n) ∧
    HasOSTimeMassGap hOSTime Δ ∧
    ∀ (Label' : Type) (supp' : Label' → Finset LinkZ4) (O' : ℕ → Label' → C(LinkField G, ℂ))
      (φ : ℕ → ℕ) (_hφ : StrictMono φ) (F' : Schwinger.Family Label')
      (hOS' : Schwinger.ScalarOSTimeData F'),
      (∀ k l, GaugeInvariant (O' k l) ∧ DependsOn (fun u => O' k l u) (supp' l : Set LinkZ4)) →
      HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F' →
      HasOSTimeMassGap hOS' Δ

/-- Tangent vectors at `1 ∈ G` of a unitary representation `ρ : G →* U(d)` inside
`Matrix (Fin d) (Fin d) ℂ`, expressed entrywise in the canonical `ℝ`-normed space `ℂ`
so no scoped matrix-norm instance is required. For compact `G`, this characterizes the
real matrix Lie algebra `𝔤_ρ = T_I(ρ(G)) ≤ 𝔲(d)` (including reducible faithful
representations as required for `Spin(4n)`). -/
def IsRepTangent {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧
    ∀ i j : Fin d, HasDerivAt (fun t : ℝ => (ρ (γ t)).1 i j) (X i j) 0

/-- Adjoint commutator endomorphism `Y ↦ [X, Y] = X Y - Y X` on a Lie-closed real
matrix submodule `𝔤 ≤ Matrix (Fin d) (Fin d) ℂ`. -/
def lieAdjointSubmodule {d : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (X : 𝔤) : 𝔤 →ₗ[ℝ] 𝔤 where
  toFun Y := ⟨X.1 * Y.1 - Y.1 * X.1, hLie X.1 X.2 Y.1 Y.2⟩
  map_add' Y Z := Subtype.ext (by simp only [Submodule.coe_add, mul_add, add_mul]; abel)
  map_smul' r Y := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub])

/-- Exact universal 1-loop asymptotic-freedom slope
`b₀(G, ρ) = (11 * d / (24 * π²)) * (C₂(G) / T(ρ))` for the 4D `(G, ρ)`-Wilson action,
characterized basis-independently via `-Tr_{𝔤_ρ}(ad_X²) = (24 π² / (11 d)) b₀ (-Re Tr_{ℂ^d}(X²))`
on the tangent matrix Lie algebra `𝔤_ρ` (recovering `oneLoopSlopeSUN 2` on `SUN 2`,
proved in `Witness.isOneLoopSlopeG_sun2`). -/
def IsOneLoopSlopeG {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (b₀ : ℝ) : Prop :=
  ∃ (𝔤 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤),
    (∀ X, X ∈ 𝔤 ↔ IsRepTangent ρ X) ∧
    (∃ X ∈ 𝔤, X ≠ 0) ∧
    ∀ X : 𝔤,
      -(LinearMap.trace ℝ 𝔤 ((lieAdjointSubmodule 𝔤 hLie X).comp (lieAdjointSubmodule 𝔤 hLie X))) =
        (24 * Real.pi ^ 2 / (11 * (d : ℝ))) * b₀ * (-(X.1 * X.1).trace.re)

/-- Existence of a scaling-limit trajectory with the universal 1-loop logarithmic slope
`b₀(G, ρ)` (`IsOneLoopSlopeG ρ b₀`, `β_k / log(a_k⁻¹) → b₀`). -/
def HasYangMills4DMassGapWithRep (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (d : ℕ) (hd : 2 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) : Prop :=
  ∃ b₀ : ℝ, IsOneLoopSlopeG ρ b₀ ∧ HasYangMills4DMassGapWithSlope G d hd ρ hρ b₀

def YangMills4DMassGapSUN (N : ℕ) (hN : 2 ≤ N) : Prop :=
  HasYangMills4DMassGapWithSlope (SUN N) N hN
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.continuous_sunUnitaryInclusion N)
    (oneLoopSlopeSUN N)

/-! ## 3. Canonical Argument-Free `Claim.*` Propositions -/

namespace Claim

/-- 4D periodic-torus Wilson-lattice scaling-limit formulation of the Jaffe–Witten Yang–Mills
Existence and Mass Gap problem across all compact simple non-Abelian Lie gauge groups `G` (requiring
existence of a faithful continuous unitary Wilson regularization `(d, ρ)` with exact universal
1-loop logarithmic scaling slope `IsOneLoopSlopeG ρ b₀` and positive uniform mass gap `Δ > 0`;
without short-distance OPE / stress-tensor Ward-identity matching or higher-spin covariant Lorentz
Wightman multiplets). -/
def yangMills4DMassGap : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G], IsCompactSimpleGaugeGroup G →
      ∃ (d : ℕ) (hd : 2 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ),
        Function.Injective ρ ∧ HasYangMills4DMassGapWithRep G d hd ρ hρ

/-- 4D periodic-torus fundamental Wilson-lattice scaling-limit formulation of the Jaffe–Witten
Yang–Mills Existence and Mass Gap problem for `SU(2)` with 1-loop asymptotic-freedom slope
`11 / (3 π²)` (`oneLoopSlopeSUN 2`). -/
def yangMills4DMassGapSU2 : Prop := YangMills4DMassGapSUN 2 le_rfl

end Claim
end TruthMines.Results.YangMills4DMassGap
