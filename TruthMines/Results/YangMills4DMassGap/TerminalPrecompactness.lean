/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness.KernelExtraction
public import TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness.GasPositivity

/-!
# Terminal compactness for the genuine finite SU(2) torus gas

The same extracted bank is used at every torus and both volume shapes.
The finite action is a sum of products of pulled-back kernels (constant
couplings are particular kernels). Each actual polymer is indexed into
that bank, so its local domain can differ and winding kernels may retain
independent indices. The bad map is fixed and measurable. The true
Kotecky–Preiss condition, empty-bad condition on the open small-plaquette
region, nonnegativity of the positive pushforward, and nonnegative
finite-volume log defect are explicit original hypotheses. No crossover,
UV stability, or continuum gap is proved by this compactness argument.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness

open Set Filter Finset MeasureTheory
open scoped Topology BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]

/-- All the finite data to evaluate one torus from the same kernel bank.
The bad map can be discontinuous, and neither the covered gas nor its
limit is assumed positive pointwise. -/
structure TorusData (X : I → Type*) [∀ i, TopologicalSpace (X i)]
    (L : Fin 4 → ℕ) [∀ d, NeZero (L d)] where
  P : Type
  polymers : Finset P
  support : P → Finset (Site4D L)
  polymerIndex : P → I
  polymerPull : ∀ p, C(GaugeConfig 2 L, X (polymerIndex p))
  actionTerms : ℕ
  factorCount : Fin actionTerms → ℕ
  actionIndex : (t : Fin actionTerms) → Fin (factorCount t) → I
  actionPull : ∀ t j, C(GaugeConfig 2 L, X (actionIndex t j))
  actionCoeff : Fin actionTerms → ℝ
  bad : GaugeConfig 2 L → Finset (Site4D L)
  bad_measurable : ∀ Γ, MeasurableSet {V | bad V ⊆ covered support Γ}
  threshold : ℝ
  threshold_pos : 0 < threshold
  good_empty : ∀ V ∈ allPlaquettesSmall L threshold, bad V = ∅
  z : P → ℝ
  a : P → ℝ
  kp : KoteckyPreissCondition (supportGraph support) z a

variable {L : Fin 4 → ℕ} [∀ d, NeZero (L d)]

/-- An actual polymer kernel on the torus, pulled back from its own
member of the original countable bank. -/
def TorusData.polymerKernel (D : TorusData X L) (K : KernelBank X) (p : D.P) :
    GaugeConfig 2 L →ᵇ ℝ :=
  (K (D.polymerIndex p)).compContinuous (D.polymerPull p)

/-- The finite action, so varying coefficients may themselves be
constant-function factors indexed in the kernel bank. -/
def TorusData.action (D : TorusData X L) (K : KernelBank X) :
    GaugeConfig 2 L →ᵇ ℝ :=
  ∑ t : Fin D.actionTerms, D.actionCoeff t •
    ∏ j : Fin (D.factorCount t), (K (D.actionIndex t j)).compContinuous (D.actionPull t j)

theorem TorusData.polymerKernel_tendsto (D : TorusData X L)
    {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hK : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i))) (p : D.P) :
    Tendsto (fun n => D.polymerKernel (K n) p) atTop (𝓝 (D.polymerKernel Klim p)) :=
  (BoundedContinuousFunction.continuous_compContinuous (D.polymerPull p)).continuousAt.tendsto.comp
    (hK (D.polymerIndex p))

theorem TorusData.action_tendsto (D : TorusData X L)
    {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hK : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i))) :
    Tendsto (fun n => D.action (K n)) atTop (𝓝 (D.action Klim)) := by
  unfold TorusData.action
  apply tendsto_finsetSum
  intro t _
  apply Tendsto.const_smul
  apply tendsto_finsetProd
  intro j _
  exact (BoundedContinuousFunction.continuous_compContinuous (D.actionPull t j)).continuousAt.tendsto.comp
    (hK (D.actionIndex t j))

/-- The actual density and normalized finite-volume partition on product
Haar, without smoothing or dropping bad coverage. -/
def TorusData.density (D : TorusData X L) (K : KernelBank X) : GaugeConfig 2 L → ℝ :=
  terminalDensity D.polymers D.support D.bad (D.action K) (D.polymerKernel K)

def TorusData.partition (D : TorusData X L) (K : KernelBank X) : ℝ :=
  ∫ V, D.density K V ∂configHaar 2 L

theorem TorusData.density_integrable (D : TorusData X L) (K : KernelBank X) :
    Integrable (D.density K) (configHaar 2 L) :=
  terminalDensity_integrable _ _ _ _ D.bad_measurable _ _

theorem TorusData.density_uniform (D : TorusData X L)
    {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hK : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i))) :
    TendstoUniformly (fun n => D.density (K n)) (D.density Klim) atTop :=
  terminalDensity_uniform _ _ _ (D.action_tendsto hK) (D.polymerKernel_tendsto hK)

/-- True KP control passes to the limit via the pointwise majorant.
This does not assume the positivity of a signed covered gas. -/
theorem TorusData.limit_activity_bound (D : TorusData X L)
    {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hK : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i)))
    (hb : ∀ n p V, ‖D.polymerKernel (K n) p V‖ ≤ ‖D.z p‖) :
    ∀ p V, ‖D.polymerKernel Klim p V‖ ≤ ‖D.z p‖ := by
  intro p V
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (D.polymerKernel_tendsto hK p)
  exact le_of_tendsto' (h.tendsto_at V).norm (fun n => hb n p V)

theorem TorusData.partition_pos (D : TorusData X L) (K : KernelBank X)
    (hb : ∀ p V, ‖D.polymerKernel K p V‖ ≤ ‖D.z p‖)
    (hn : ∀ᵐ V ∂configHaar 2 L, 0 ≤ D.density K V) :
    0 < D.partition K :=
  terminalDensity_integral_pos D.polymers D.support D.bad D.bad_measurable
    (D.action K) (D.polymerKernel K) D.threshold_pos D.good_empty D.kp hb hn

variable {J : Type*} {Ls : J → Bool → Fin 4 → ℕ} [∀ p b d, NeZero (Ls p b d)]

/-- The single-minus-double real log defect. The Boolean labels are the
single (false) and double (true) shapes in the source formulation. -/
def terminalLogDefect (D : ∀ p b, TorusData X (Ls p b)) (K : KernelBank X) (p : J) : ℝ :=
  2*Real.log ((D p false).partition K) - Real.log ((D p true).partition K)

variable [Countable I] [∀ i, CompactSpace (X i)]

/-- Theorem 1: one strict subsequence for the whole bounded equicontinuous
bank, uniform and L1 convergence of each actual signed torus density,
strict positivity of each limiting integral, and finite nonnegative
single/double log-defect limits. The arbitrary input sequence may be any
selected sequence of ultraviolet representatives. The original positive
pushforward and nonnegative finite-volume log-defect inputs are retained. -/
theorem terminal_precompactness (D : ∀ p b, TorusData X (Ls p b))
    (K : ℕ → KernelBank X)
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ‖K n i‖ ≤ M)
    (he : ∀ i, Equicontinuous
      ((↑) : (range (fun n => K n i)) → X i → ℝ))
    (hbound : ∀ n p b q V, ‖(D p b).polymerKernel (K n) q V‖ ≤ ‖(D p b).z q‖)
    (hnonneg : ∀ n p b, ∀ᵐ V ∂configHaar 2 (Ls p b), 0 ≤ (D p b).density (K n) V)
    (hdefect : ∀ n p, 0 ≤ terminalLogDefect D (K n) p) :
    ∃ (φ : ℕ → ℕ) (Klim : KernelBank X), StrictMono φ ∧
      (∀ i, Klim i ∈ closure (range (fun n => K n i))) ∧
      (∀ i, Tendsto (fun n => K (φ n) i) atTop (𝓝 (Klim i))) ∧
      (∀ p b,
        TendstoUniformly (fun n => (D p b).density (K (φ n))) ((D p b).density Klim) atTop ∧
        Tendsto (fun n => ∫ V, |(D p b).density (K (φ n)) V -
          (D p b).density Klim V| ∂configHaar 2 (Ls p b)) atTop (𝓝 0) ∧
        0 < (D p b).partition Klim ∧
        Tendsto (fun n => (D p b).partition (K (φ n))) atTop (𝓝 ((D p b).partition Klim))) ∧
      (∀ p, 0 ≤ terminalLogDefect D Klim p ∧
        Tendsto (fun n => terminalLogDefect D (K (φ n)) p)
          atTop (𝓝 (terminalLogDefect D Klim p))) := by
  obtain ⟨φ,Klim,hφ,hclosed,hlim⟩ := exists_common_kernel_subseq K hb he
  let K' := fun n => K (φ n)
  have hunif (p : J) (b : Bool) := (D p b).density_uniform hlim
  have hnon (p : J) (b : Bool) :
      ∀ᵐ V ∂configHaar 2 (Ls p b), 0 ≤ (D p b).density Klim V :=
    uniform_nonneg_ae _ (fun n => hnonneg (φ n) p b) (hunif p b)
  have hpos (p : J) (b : Bool) : 0 < (D p b).partition Klim :=
    (D p b).partition_pos Klim ((D p b).limit_activity_bound hlim
      (fun n => hbound (φ n) p b)) (hnon p b)
  have hZ (p : J) (b : Bool) :
      Tendsto (fun n => (D p b).partition (K' n)) atTop (𝓝 ((D p b).partition Klim)) :=
    uniform_integral_tendsto _ (fun n => (D p b).density_integrable (K' n))
      ((D p b).density_integrable Klim) (hunif p b)
  refine ⟨φ,Klim,hφ,hclosed,hlim,fun p b => ⟨hunif p b,?_,hpos p b,hZ p b⟩,?_⟩
  · exact uniform_integral_abs_tendsto _ (fun n => (D p b).density_integrable (K' n))
      ((D p b).density_integrable Klim) (hunif p b)
  · intro p
    have hlog (b : Bool) := (Real.continuousAt_log (hpos p b).ne').tendsto.comp (hZ p b)
    have hl : Tendsto (fun n => terminalLogDefect D (K' n) p)
        atTop (𝓝 (terminalLogDefect D Klim p)) := by
      exact (tendsto_const_nhds.mul (hlog false)).sub (hlog true)
    exact ⟨ge_of_tendsto' hl (fun n => hdefect (φ n) p),hl⟩

end TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
