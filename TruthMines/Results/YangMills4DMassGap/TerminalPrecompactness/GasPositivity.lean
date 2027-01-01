/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness.GasContinuity
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
public import Mathlib.Topology.Order.IntermediateValue

/-! # Positivity on the actual good configuration region

The Kotecky–Preiss hypothesis used here is the native one; it gives a
positive unconstrained real hard-core partition by nonvanishing along
the segment of smaller activities. The covered partition can be signed
elsewhere. The input a.e. nonnegativity belongs to the true positive
pushforward and is retained.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness

open Filter Set Finset MeasureTheory
open scoped Topology BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover

variable {P X : Type*} [DecidableEq X]

/-- A real hard-core partition with actual Dobrushin control is positive,
because the same bound holds when all activities are scaled from zero. -/
theorem polymerPartition_pos_of_dobrushin (G : SimpleGraph P) (Λ : Finset P)
    {w : P → ℝ} {μ : P → ℝ} (h : DobrushinCondition G w μ) :
    0 < polymerPartition G Λ w := by
  classical
  let f : ℝ → ℝ := fun t => polymerPartition G Λ (fun p => t*w p)
  have hf : Continuous f := by
    unfold f polymerPartition
    exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => by fun_prop
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = polymerPartition G Λ w := by simp [f]
  by_contra! hh
  have hz : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0,hf1]; exact ⟨hh,by norm_num⟩
  obtain ⟨t,ht,ht0⟩ := (intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn) hz
  have hsmall (p : P) : ‖t*w p‖ ≤ ‖w p‖ := by
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact (h.mono hsmall).partition_ne_zero Λ ht0

/-- Empty mandatory coverage is the existing unconstrained hard-core gas. -/
theorem mandatoryGas_empty_eq (polymers : Finset P) (support : P → Finset X) (K : P → ℝ) :
    mandatoryGas polymers support ∅ K = polymerPartition (supportGraph support) polymers K := by
  classical
  simp [mandatoryGas, polymerPartition]

/-- Quantitative positive lower bound for the genuine unconstrained gas.
The fixed majorants, not the sign of individual activities, enter. -/
theorem mandatoryGas_empty_lower (polymers : Finset P) (support : P → Finset X)
    {K z a : P → ℝ} (hKP : KoteckyPreissCondition (supportGraph support) z a)
    (hK : ∀ p, ‖K p‖ ≤ ‖z p‖) :
    Real.exp (-∑ p ∈ polymers, ‖z p‖ * Real.exp (a p)) ≤
      mandatoryGas polymers support ∅ K := by
  classical
  have hD := hKP.dobrushinCondition.mono hK
  have hp := polymerPartition_pos_of_dobrushin (supportGraph support) polymers hD
  have hh := hD.norm_partition_sdiff_le polymers polymers
  rw [Finset.sdiff_self, polymerPartition_empty, norm_one, Real.norm_of_nonneg hp.le] at hh
  rw [mandatoryGas_empty_eq]
  calc
    _ ≤ Real.exp (-∑ p ∈ polymers, ‖z p‖ * Real.exp (a p)) *
        (Real.exp (∑ p ∈ polymers, ‖z p‖ * Real.exp (a p)) *
          polymerPartition (supportGraph support) polymers K) := by
      simpa using mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

variable {L : Fin 4 → ℕ} [∀ d, NeZero (L d)]

/-- A real open good region on the actual finite torus: all single
plaquette energies are strictly below the fixed positive threshold. -/
def allPlaquettesSmall (L : Fin 4 → ℕ) (τ : ℝ) : Set (GaugeConfig 2 L) :=
  {V | ∀ p : Plaquette4D L, 1 - halfTrace (plaquetteHolonomy V p) < τ}

theorem allPlaquettesSmall_open (L : Fin 4 → ℕ) (τ : ℝ) :
    IsOpen (allPlaquettesSmall L τ) := by
  classical
  letI : Fintype (Plaquette4D L) := inferInstance
  letI : Finite (Plaquette4D L) := inferInstance
  rw [show allPlaquettesSmall L τ = ⋂ p : Plaquette4D L, {V : GaugeConfig 2 L |
    1-halfTrace (plaquetteHolonomy V p) < τ} by
      ext V; simp [allPlaquettesSmall]]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_lt (continuous_const.sub (continuous_halfTrace.comp (continuous_plaquetteHolonomy p)))
      continuous_const

omit [∀ d, NeZero (L d)] in
theorem identity_mem_allPlaquettesSmall {τ : ℝ} (hτ : 0 < τ) :
    (fun _ => 1 : GaugeConfig 2 L) ∈ allPlaquettesSmall L τ := by
  intro p
  have hh : halfTrace (1 : SUN 2) = 1 := by norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  simpa [plaquetteHolonomy,hh] using hτ

theorem allPlaquettesSmall_measure_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < configHaar 2 L (allPlaquettesSmall L τ) :=
  (allPlaquettesSmall_open L τ).measure_pos _
    ⟨_, identity_mem_allPlaquettesSmall hτ⟩

/-- Strict positivity of the limiting torus integral. The hypothesis
that no site is bad when all plaquettes are small is the actual geometric
input about the fixed bad map; neither the positive support of the density
nor the positivity of its integral is assumed. -/
theorem terminalDensity_integral_pos (polymers : Finset P) (support : P → Finset X)
    (bad : GaugeConfig 2 L → Finset X)
    (hb : ∀ Γ, MeasurableSet {V | bad V ⊆ covered support Γ})
    (A : GaugeConfig 2 L →ᵇ ℝ) (K : P → GaugeConfig 2 L →ᵇ ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hgood : ∀ V ∈ allPlaquettesSmall L τ, bad V = ∅)
    {z a : P → ℝ} (hKP : KoteckyPreissCondition (supportGraph support) z a)
    (hK : ∀ p V, ‖K p V‖ ≤ ‖z p‖)
    (hQ : ∀ᵐ V ∂configHaar 2 L, 0 ≤ terminalDensity polymers support bad A K V) :
    0 < ∫ V, terminalDensity polymers support bad A K V ∂configHaar 2 L := by
  have hi := terminalDensity_integrable (configHaar 2 L) polymers support bad hb A K
  rw [integral_pos_iff_support_of_nonneg_ae hQ hi]
  have hsub : allPlaquettesSmall L τ ⊆ Function.support (terminalDensity polymers support bad A K) := by
    intro V hV
    have hgas := mandatoryGas_empty_lower polymers support hKP (fun p => hK p V)
    have hpos : 0 < mandatoryGas polymers support (bad V) (fun p => K p V) := by
      rw [hgood V hV]
      exact (Real.exp_pos _).trans_le hgas
    exact (mul_pos (Real.exp_pos _) hpos).ne'
  exact (allPlaquettesSmall_measure_pos hτ).trans_le (measure_mono hsub)

end TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
