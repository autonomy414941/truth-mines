/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ContinuumBarePartitions
public import TruthMines.Results.YangMills4DMassGap.ContinuumNoncollapse
public import TruthMines.Results.YangMills4DMassGap.ContinuumRotationRestoration
public import TruthMines.Results.YangMills4DMassGap.ContinuumBoxPath
public import TruthMines.Results.YangMills4DMassGap.ContinuumUpperEnergy

/-! # Conditional continuum reduction against the frozen claims

The genuine transfer-to-limit argument is kept separate from the
unproved ultraviolet transport, spatial box contraction, construction
of the fixed-stencil continuum limit, and the Cell-3 inputs. In
particular the trace realization, slab-insertion covariance and
fourth-moment control are explicit; the period is the actual time
side of the original torus.

The final theorem consumes independently supplied continuum and
Wightman inputs, including the massive Minkowski support condition.
It derives the OS gap on every specified reflected-double limit
and nontriviality of the vacuum complement. This is *conditional*,
not a proof that UVS and box contraction alone imply the frozen
Yang--Mills claims. No claim is added to Statement.lean. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

section Wilson

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ)
    {Label : Type} {F : Schwinger.Family Label}

/-- Simultaneous true Wilson trace and slab-insertion realization
on an actual scaling sequence. The entry is a quantitative bare
partition bound at every sufficiently refined spatial box. The
growing final time extent is exactly L(k,0); the dense test states
are the actual quantized Schwinger polynomials, not abstract
states in a separately stipulated limiting Hilbert space. -/
structure WilsonBoxApproximation
    (a β : ℕ→ℝ) (L : ℕ→Fin 4→ℕ) (hL : ∀ k μ,NeZero (L k μ))
    (hOS : Schwinger.ScalarOSTimeData F) (m : ℝ) where
  Fiber : ℕ→Type
  [fiberNormed : ∀ k,NormedAddCommGroup (Fiber k)]
  [fiberInner : ∀ k,InnerProductSpace ℂ (Fiber k)]
  [fiberComplete : ∀ k,CompleteSpace (Fiber k)]
  transfer : ∀ k,ThermalTransfer (Fiber k)
  entryPeriod : ℕ→ℕ
  radius : ℝ
  radius_pos : 0<radius
  trace_realization : ∀ k, letI := hL k; WilsonTraceRealization ρ (L k) (transfer k) (β k)
  bare_entry : ∀ᶠ k in atTop, ∃ hp : 0<entryPeriod k,
    a k*(entryPeriod k:ℝ)≤radius ∧
    (letI := hL k
     boxLogPurity ρ (L k) (β k) (entryPeriod k) hp≤Real.log (1+Real.exp (-2*m*radius)))
  width : ℕ→Schwinger.TestPolynomial Label→ℕ
  insertion : ∀ k,Schwinger.TestPolynomial Label→(Fiber k→L[ℂ]Fiber k)
  width_bound : ∀ q,∃ B:ℝ,∀ᶠ k in atTop,a k*width k q≤B
  fourth_remainder : ∀ q,Tendsto (fun k=>(transfer k).defect (L k 0)*
    (transfer k).fourth (L k 0) (width k q) (insertion k q)) atTop (𝓝 0)
  covariance_limit : ∀ q (t : ℝ≥0), Tendsto
    (fun k=>(transfer k).covariance (L k 0) (width k q) ⌊(t:ℝ)/a k⌋₊ (insertion k q))
    atTop (𝓝 (connected (Schwinger.intrinsicT hOS) (Schwinger.intrinsicVacuum hOS)
      (FormDomain.quantize (Schwinger.schwingerForm F hOS.reflected) q) t))

attribute [instance] WilsonBoxApproximation.fiberNormed WilsonBoxApproximation.fiberInner
  WilsonBoxApproximation.fiberComplete

variable {ρ} {a β : ℕ→ℝ} {L : ℕ→Fin 4→ℕ} {hL : ∀ k μ,NeZero (L k μ)}
    {hOS : Schwinger.ScalarOSTimeData F} {m : ℝ}

/-- No continuum gap is assumed in the approximation. The
bare entry alone selects the vacuum and gives the uniform long
period estimate; the actual covariance and fourth remainder
then identify the intrinsic OS gap. -/
theorem WilsonBoxApproximation.massGap
    (D : WilsonBoxApproximation ρ a β L hL hOS m)
    (ha : ∀ k,0<a k) (ha₀ : Tendsto a atTop (𝓝 0))
    (hP : Tendsto (fun k=>a k*(L k 0:ℝ)) atTop atTop) (hm : 0<m) :
    HasOSTimeMassGap hOS m := by
  have hentry : UniformPhysicalBoxEntry D.transfer D.entryPeriod a D.radius m atTop := by
    filter_upwards [D.bare_entry] with k ⟨hp,hL',he⟩
    let _ := hL k
    exact ⟨hp,hL',thermalEntry_of_wilson_logPurity ρ (L k) (D.transfer k) (β k)
      (D.trace_realization k) _ hp (Real.exp_pos _).le he⟩
  intro t
  exact physical_gap_of_uniform_box_entry _ (Schwinger.intrinsicT_zero hOS)
    (Schwinger.intrinsicT_add hOS) (Schwinger.intrinsicT_isPositive hOS)
    _ (Schwinger.intrinsicVacuum_norm hOS) (Schwinger.intrinsicT_vacuum hOS)
    _ (FormDomain.denseRange_quantize (Schwinger.schwingerForm F hOS.reflected))
    D.transfer D.entryPeriod (fun k=>L k 0) D.width D.insertion ha ha₀ hP D.width_bound
    D.radius_pos hm hentry D.fourth_remainder D.covariance_limit t

/-- A surviving actual reflected-pair covariance. The lower bound
must be established with the same renormalized cutoff insertion,
not merely a nonzero finite-link function. -/
def WilsonBoxApproximation.PositiveCovariance (D : WilsonBoxApproximation ρ a β L hL hOS m) : Prop :=
  ∃ q : Schwinger.TestPolynomial Label, ∃ (t : ℝ≥0) (c : ℝ),0<c ∧
    ∀ᶠ k in atTop,c≤‖(D.transfer k).covariance (L k 0) (D.width k q)
      ⌊(t:ℝ)/a k⌋₊ (D.insertion k q)‖

theorem WilsonBoxApproximation.noncollapse
    (D : WilsonBoxApproximation ρ a β L hL hOS m) (h : D.PositiveCovariance) :
    ∃ z : vacuumOrthogonal (Schwinger.intrinsicVacuum hOS),z≠0 := by
  obtain ⟨q,t,c,hc,hbound⟩ := h
  exact vacuumOrthogonal_nontrivial_of_covariance_limit _ _
    (Schwinger.intrinsicVacuum_norm hOS) (Schwinger.intrinsicT_vacuum hOS)
    (FormDomain.quantize (Schwinger.schwingerForm F hOS.reflected) q) t _
    (D.covariance_limit q t) hc hbound

end Wilson

section ClaimBridge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {hd : 2≤d} {ρ : G→*Matrix.unitaryGroup (Fin d) ℂ} {hρ : Continuous ρ}
    {b₀ : ℝ} {a β : ℕ→ℝ} {L : ℕ→Fin 4→ℕ}
    {Label : Type} {l₀ : Label} {O : ℕ→Label→C(LinkField G,ℂ)} {F : Schwinger.Family Label}
    {m : ℝ}

/-- Conditional master implication. All inputs which are not a
consequence of the bare partition contraction are visible. In
particular a continuum massive Wightman continuation and the
non-Wick off-diagonal cumulant witnesses are independent
requirements. Neither the frozen Claim nor any OS mass-gap
statement is used as a premise. -/
theorem continuumMaster_withSlope
    (hTr : YangMillsScalingTrajectory a β L b₀)
    (hCurv : FixedStencilCurvatureLimit ρ hρ hTr l₀ O F)
    (hOSTime : Schwinger.ScalarOSTimeData F)
    (hOS₀ : Schwinger.ScalarOsterwalderSchrader (fun n _=>F n (fun _=>l₀)))
    (W : Wightman.DistributionFamily) (dW : Wightman.Axioms W)
    (Φ : FormDomain.PhysicalHilbert (Schwinger.schwingerForm _ hOS₀.reflected) ≃ₗᵢ[ℂ]
      Wightman.Hilbert (Wightman.positivity dW))
    (hm : 0<m)
    (hContinuation : ScalarWightmanContinuation (fun n _=>F n (fun _=>l₀)) hOS₀ W dW m Φ)
    (hNonWickEuclidean : NotWickGaussianOffDiagonal (fun n _=>F n (fun _=>l₀)))
    (hNonWickMinkowski : NotWickGaussianOffDiagonal (fun n _=>W n))
    (D : WilsonBoxApproximation ρ a β L hTr.neZero hOSTime m)
    (D₀ : WilsonBoxApproximation ρ a β L hTr.neZero hOS₀.timeData m)
    (hNoncollapse : D₀.PositiveCovariance)
    (hAll : ∀ (Label' : Type) (supp' : Label'→Finset LinkZ4) (O' : ℕ→Label'→C(LinkField G,ℂ))
      (φ : ℕ→ℕ),StrictMono φ → ∀ (F' : Schwinger.Family Label')
      (hOS' : Schwinger.ScalarOSTimeData F'),
      (∀ k l,GaugeInvariant (O' k l) ∧ DependsOn (fun u=>O' k l u) (supp' l:Set LinkZ4)) →
      HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F' →
      Nonempty (WilsonBoxApproximation ρ (a ∘ φ) (β ∘ φ) (L ∘ φ)
        (fun k=>hTr.neZero (φ k)) hOS' m)) :
    HasYangMills4DMassGapWithSlope G d hd ρ hρ b₀ := by
  refine ⟨m,a,β,L,hTr,Label,l₀,O,F,hCurv,hOSTime,hOS₀,W,dW,Φ,hm,hContinuation,
    D₀.noncollapse hNoncollapse,hNonWickEuclidean,hNonWickMinkowski,
    D.massGap hTr.mesh_pos hTr.mesh_zero (hTr.phys_vol 0) hm,?_⟩
  intro Label' supp' O' φ hφ F' hOS' hInv hDouble
  obtain ⟨D'⟩ := hAll Label' supp' O' φ hφ F' hOS' hInv hDouble
  exact D'.massGap (fun k=>hTr.mesh_pos (φ k)) (hTr.mesh_zero.comp hφ.tendsto_atTop)
    ((hTr.phys_vol 0).comp hφ.tendsto_atTop) hm

end ClaimBridge

section Certificates

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) (b₀ : ℝ)

/-- The explicit outstanding continuum data for the conditional
reduction. This is a certificate of independent hypotheses, NOT
an asserted existence theorem. It contains neither a Claim nor
any field asserting an OS gap or nontriviality of the limit Hilbert
space. Those conclusions come from the preceding native proofs. -/
structure ContinuumCellInputs where
  rate : ℝ
  rate_pos : 0<rate
  mesh : ℕ→ℝ
  coupling : ℕ→ℝ
  sides : ℕ→Fin 4→ℕ
  trajectory : YangMillsScalingTrajectory mesh coupling sides b₀
  Label : Type
  scalarLabel : Label
  observables : ℕ→Label→C(LinkField G,ℂ)
  family : Schwinger.Family Label
  curvature : FixedStencilCurvatureLimit ρ hρ trajectory scalarLabel observables family
  timeData : Schwinger.ScalarOSTimeData family
  scalarOS : Schwinger.ScalarOsterwalderSchrader (fun n _=>family n (fun _=>scalarLabel))
  wightman : Wightman.DistributionFamily
  wightmanAxioms : Wightman.Axioms wightman
  wickIsometry : FormDomain.PhysicalHilbert (Schwinger.schwingerForm _ scalarOS.reflected) ≃ₗᵢ[ℂ]
    Wightman.Hilbert (Wightman.positivity wightmanAxioms)
  continuation : ScalarWightmanContinuation (fun n _=>family n (fun _=>scalarLabel))
    scalarOS wightman wightmanAxioms rate wickIsometry
  nonWickEuclidean : NotWickGaussianOffDiagonal (fun n _=>family n (fun _=>scalarLabel))
  nonWickMinkowski : NotWickGaussianOffDiagonal (fun n _=>wightman n)
  mainTransfer : WilsonBoxApproximation ρ mesh coupling sides trajectory.neZero timeData rate
  scalarTransfer : WilsonBoxApproximation ρ mesh coupling sides trajectory.neZero scalarOS.timeData rate
  localCovariance : scalarTransfer.PositiveCovariance
  allTransfers : ∀ (Label' : Type) (supp' : Label'→Finset LinkZ4) (O' : ℕ→Label'→C(LinkField G,ℂ))
      (φ : ℕ→ℕ),StrictMono φ → ∀ (F' : Schwinger.Family Label')
      (hOS' : Schwinger.ScalarOSTimeData F'),
      (∀ k l,GaugeInvariant (O' k l) ∧ DependsOn (fun u=>O' k l u) (supp' l:Set LinkZ4)) →
      HasReflectedDoubleOffDiagLimit ρ hρ trajectory O' φ F' →
      Nonempty (WilsonBoxApproximation ρ (mesh ∘ φ) (coupling ∘ φ) (sides ∘ φ)
        (fun k=>trajectory.neZero (φ k)) hOS' rate)

theorem ContinuumCellInputs.massGapWithSlope {ρ hρ b₀}
    (C : ContinuumCellInputs ρ hρ b₀) (hd : 2≤d) :
    HasYangMills4DMassGapWithSlope G d hd ρ hρ b₀ :=
  continuumMaster_withSlope C.trajectory C.curvature C.timeData C.scalarOS C.wightman C.wightmanAxioms
    C.wickIsometry C.rate_pos C.continuation C.nonWickEuclidean C.nonWickMinkowski
    C.mainTransfer C.scalarTransfer C.localCovariance C.allTransfers

end Certificates

/-- Stage 1: the native SU(2) representation and exact one-loop
slope of the frozen claim, under the independent inputs. -/
theorem continuumMaster_SU2
    (h : Nonempty (ContinuumCellInputs (CompactGraph.sunUnitaryInclusion 2)
      (CompactGraph.continuous_sunUnitaryInclusion 2) (oneLoopSlopeSUN 2))) :
    Claim.yangMills4DMassGapSU2 :=
  let ⟨C⟩ := h
  C.massGapWithSlope le_rfl

/-- Stage 2: a compatible faithful representation, universal slope
and the independent continuum inputs for every compact simple group
are required. A fundamental SU(2) witness or a center-twist estimate
cannot fill these hypotheses for centerless groups. -/
theorem continuumMaster_allSimple
    (h : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G],
      IsCompactSimpleGaugeGroup G →
      ∃ (d : ℕ) (_hd : 2≤d) (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) (b₀ : ℝ),
        Function.Injective ρ ∧ IsOneLoopSlopeG ρ b₀ ∧ Nonempty (ContinuumCellInputs ρ hρ b₀)) :
    Claim.yangMills4DMassGap := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨d,hd,ρ,hρ,b₀,hfaith,hslope,⟨C⟩⟩ := h G hG
  exact ⟨d,hd,ρ,hρ,hfaith,b₀,hslope,C.massGapWithSlope hd⟩

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
