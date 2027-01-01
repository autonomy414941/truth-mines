/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Statement
public import TruthMines.Results.YangMills4DMassGap.ContinuumBoxContraction

/-! # Bare Wilson partition ratios and normalized blocking

The actual Wilson weight is a finite positive measure. Its mass is
the partition function. In particular a normalized probability
blocking preserves the *unnormalized* full and half box masses,
irrespective of the form of the blocked density. The logarithmic
and Schatten-transfer criteria refer to exactly these masses.

Uniform ultraviolet scale transport is not established here. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ProbabilityTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

section Wilson

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {d : ℕ} (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ)
  (L : Fin 4→ℕ) [∀ μ,NeZero (L μ)]

/-- The unnormalized Wilson law on the actual periodic finite box. -/
def bareWilsonMeasure (β : ℝ) : Measure (Link4D L→G) :=
  (configHaarG G L).withDensity (fun U=>ENNReal.ofReal (Real.exp (-wilsonActionG ρ β U)))

omit [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem bareWilsonWeight_continuous (hρ : Continuous ρ) (β : ℝ) :
    Continuous (fun U : Link4D L→G=>Real.exp (-wilsonActionG ρ β U)) := by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  unfold wilsonActionG plaquetteHolonomyG
  exact Real.continuous_exp.comp (continuous_const.mul <| continuous_finsetSum _ fun _ _ =>
    continuous_const.sub ((hcT.comp (hρ.comp (by fun_prop))).div_const _)).neg

theorem bareWilsonMeasure_mass (hρ : Continuous ρ) (β : ℝ) :
    bareWilsonMeasure ρ L β univ = ENNReal.ofReal (partitionFunctionG ρ L β) := by
  have hint := (bareWilsonWeight_continuous ρ L hρ β).integrable_of_hasCompactSupport
    (μ:=configHaarG G L) (.of_compactSpace _)
  unfold bareWilsonMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _=> (Real.exp_pos _).le)]
  rfl

theorem partitionFunctionG_positive (hρ : Continuous ρ) (β : ℝ) :
    0<partitionFunctionG ρ L β := by
  have hc := bareWilsonWeight_continuous ρ L hρ β
  have hint := hc.integrable_of_hasCompactSupport (μ:=configHaarG G L) (.of_compactSpace _)
  obtain ⟨U₀,_,hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  calc
    0 < Real.exp (-wilsonActionG ρ β U₀) := Real.exp_pos _
    _ = ∫ _ : Link4D L→G,Real.exp (-wilsonActionG ρ β U₀) ∂configHaarG G L := by simp [Measure.real]
    _ ≤ partitionFunctionG ρ L β :=
      integral_mono (integrable_const _) hint fun U=>hU₀ (Set.mem_univ U)

/-- Independence of the actual bare Wilson partition ratio from
two independently chosen normalized stochastic blockings. -/
theorem bareWilsonPurity_normalized_blocking {L' : Fin 4→ℕ} [∀ μ,NeZero (L' μ)]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (hρ : Continuous ρ) (β : ℝ)
    (K : Kernel (Link4D L→G) X) [IsMarkovKernel K]
    (K' : Kernel (Link4D L'→G) Y) [IsMarkovKernel K'] :
    barePurityDefect (K ∘ₘ bareWilsonMeasure ρ L β) (K' ∘ₘ bareWilsonMeasure ρ L' β)=
      partitionFunctionG ρ L β^2/partitionFunctionG ρ L' β-1 := by
  rw [barePurityDefect_normalized_blocking]
  unfold barePurityDefect
  rw [bareWilsonMeasure_mass ρ L hρ,bareWilsonMeasure_mass ρ L' hρ,
    ENNReal.toReal_ofReal (partitionFunctionG_positive ρ L hρ β).le,
    ENNReal.toReal_ofReal (partitionFunctionG_positive ρ L' hρ β).le]

end Wilson

/-- A variable time extent with unchanged spatial sides. -/
def timeBox (L : Fin 4→ℕ) (p : ℕ) : Fin 4→ℕ :=
  fun μ=>if μ=0 then p else L μ

theorem timeBox_neZero (L : Fin 4→ℕ) [∀ μ,NeZero (L μ)]
    {p : ℕ} (hp : 0<p) : ∀ μ,NeZero (timeBox L p μ) := by
  intro μ
  unfold timeBox
  split
  · exact ⟨hp.ne'⟩
  · infer_instance

section Trace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ)
  (L : Fin 4→ℕ) [∀ μ,NeZero (L μ)]

/-- The literal partition function on the unchanged spatial box. -/
def boxPartition (β : ℝ) (p : ℕ) (hp : 0<p) : ℝ :=
  letI := timeBox_neZero L hp
  partitionFunctionG ρ (timeBox L p) β

/-- Bare reciprocal purity at half-time p and full-time 2p. -/
def boxPurityDefect (β : ℝ) (p : ℕ) (hp : 0<p) : ℝ :=
  boxPartition ρ L β p hp^2/boxPartition ρ L β (2*p) (by omega)-1

/-- The logarithmic Rényi-2 entry used by UVS and the box estimates. -/
def boxLogPurity (β : ℝ) (p : ℕ) (hp : 0<p) : ℝ :=
  2*Real.log (boxPartition ρ L β p hp)-Real.log (boxPartition ρ L β (2*p) (by omega))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Identification with the actual trace at every positive period on
the same spatial box. For a general group, this is an explicit
transfer-model input; it is not obtained from positivity of an
arbitrary abstract operator. -/
def WilsonTraceRealization (T : ThermalTransfer H) (β : ℝ) : Prop :=
  ∀ p (hp : 0<p),T.Z p=boxPartition ρ L β p hp

theorem boxPurityDefect_eq_transfer (T : ThermalTransfer H) (β : ℝ)
    (hT : WilsonTraceRealization ρ L T β) (p : ℕ) (hp : 0<p) :
    boxPurityDefect ρ L β p hp=T.defect p := by
  unfold boxPurityDefect ThermalTransfer.defect
  rw [←hT p hp,←hT (2*p) (by omega)]

theorem boxLogPurity_eq_transfer (T : ThermalTransfer H) (β : ℝ)
    (hT : WilsonTraceRealization ρ L T β) (p : ℕ) (hp : 0<p) :
    boxLogPurity ρ L β p hp = Real.log (1+T.defect p) := by
  unfold boxLogPurity ThermalTransfer.defect
  rw [←hT p hp,←hT (2*p) (by omega)]
  have hpos := T.pos p hp
  have hpos' := T.pos (2*p) (by omega)
  rw [show 1+(T.Z p^2/T.Z (2*p)-1)=T.Z p^2/T.Z (2*p) by ring,
    Real.log_div (pow_ne_zero _ hpos.ne') hpos'.ne',Real.log_pow]
  push_cast
  ring

/-- The actual bare log-ratio entry transfers to the operator
defect. This uses the supplied trace realization; no extra
hypothesis on the blocked action is needed. -/
theorem thermalEntry_of_wilson_logPurity (T : ThermalTransfer H) (β : ℝ)
    (hT : WilsonTraceRealization ρ L T β) (p : ℕ) (hp : 0<p) {b : ℝ}
    (hb : 0≤b) (h : boxLogPurity ρ L β p hp≤Real.log (1+b)) :
    T.defect p≤b := by
  rw [boxLogPurity_eq_transfer ρ L T β hT p hp] at h
  have hd := T.defect_nonneg hp
  have hE := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity : 0<1+T.defect p),
    Real.exp_log (by positivity : 0<1+b)] at hE
  linarith

end Trace
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
