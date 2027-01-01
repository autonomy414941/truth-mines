/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ContinuumBarePartitions

/-! # Conditional finite box path

Uniform UV transport supplies a bound on the actual bare logarithmic
partition ratio. A contraction inequality along a specified sequence
of boxes then supplies the actual entry ratio on its terminal
box. Both the contraction inequality and the physical scale
window at that terminal box are inputs. This does not establish
the finite-coupling BR threshold or any UV estimate. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

section Masses
variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- The two log partition masses in the UV transport criterion. -/
def bareLogPurity (μ : Measure X) (ν : Measure Y) : ℝ :=
  2*Real.log (μ univ).toReal-Real.log (ν univ).toReal

/-- The ratio of a twisted bare mass to its untwisted bare mass. -/
def bareTwistRatio (μ : Measure X) (ν : Measure Y) : ℝ :=
  (μ univ).toReal/(ν univ).toReal

theorem bareLogPurity_normalized_blocking (μ : Measure X) (ν : Measure Y)
    (K : Kernel X X') [IsMarkovKernel K] (K' : Kernel Y Y') [IsMarkovKernel K'] :
    bareLogPurity (K ∘ₘ μ) (K' ∘ₘ ν)=bareLogPurity μ ν := by
  unfold bareLogPurity
  rw [Measure.comp_apply_univ,Measure.comp_apply_univ]

theorem bareTwistRatio_normalized_blocking (μ : Measure X) (ν : Measure Y)
    (K : Kernel X X') [IsMarkovKernel K] (K' : Kernel Y Y') [IsMarkovKernel K'] :
    bareTwistRatio (K ∘ₘ μ) (K' ∘ₘ ν)=bareTwistRatio μ ν := by
  unfold bareTwistRatio
  rw [Measure.comp_apply_univ,Measure.comp_apply_univ]

end Masses

section Path
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (ρ : G→*Matrix.unitaryGroup (Fin d) ℂ)

def boxPathLogPurity (β : ℝ) (B : ℕ→Fin 4→ℕ) (hB : ∀ j μ,NeZero (B j μ))
    (p : ℕ→ℕ) (hp : ∀ j,0<p j) (j : ℕ) : ℝ :=
  letI := hB j
  boxLogPurity ρ (B j) β (p j) (hp j)

/-- Uniform UV entry bound M and a quantitative contraction along
a path of actual bare boxes imply the iterated bound. The boxes
are all at the displayed bare coupling β. A contraction theorem
comparing them, rather than an estimate of a different blocked
action, is needed as the step hypothesis. -/
theorem boxPathLogPurity_le (β : ℝ) (B : ℕ→Fin 4→ℕ) (hB : ∀ j μ,NeZero (B j μ))
    (p : ℕ→ℕ) (hp : ∀ j,0<p j) {q M : ℝ} (hq : 0≤q)
    (hUV : boxPathLogPurity ρ β B hB p hp 0≤M)
    (hBR : ∀ j,boxPathLogPurity ρ β B hB p hp (j+1)≤q*boxPathLogPurity ρ β B hB p hp j)
    (j : ℕ) :
    boxPathLogPurity ρ β B hB p hp j≤q^j*M := by
  induction j with
  | zero => simpa using hUV
  | succ j ih =>
    calc
      _ ≤ q*boxPathLogPurity ρ β B hB p hp j := hBR j
      _ ≤ q*(q^j*M) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ];ring

/-- The same number of supplied contraction steps works for a
whole refinement tower if the UV bound and contraction factor
are uniform. The endpoint may be identified with the spatial box
of the long-period transfer; the physical entry radius must
still be checked there. -/
theorem boxPathLogPurity_uniform_entry (β : ℕ→ℝ)
    (B : ℕ→ℕ→Fin 4→ℕ) (hB : ∀ k j μ,NeZero (B k j μ))
    (p : ℕ→ℕ→ℕ) (hp : ∀ k j,0<p k j) {q M ε : ℝ} (hq : 0≤q) (hq' : q<1)
    (hε : 0<ε)
    (hUV : ∀ k,boxPathLogPurity ρ (β k) (B k) (hB k) (p k) (hp k) 0≤M)
    (hBR : ∀ k j,boxPathLogPurity ρ (β k) (B k) (hB k) (p k) (hp k) (j+1)≤
      q*boxPathLogPurity ρ (β k) (B k) (hB k) (p k) (hp k) j) :
    ∃ j:ℕ,∀ k,boxPathLogPurity ρ (β k) (B k) (hB k) (p k) (hp k) j≤ε := by
  have hlim : Tendsto (fun j:ℕ=>q^j*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const M
  obtain ⟨j,hj⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε)))
  exact ⟨j,fun k=>(boxPathLogPurity_le ρ (β k) (B k) (hB k) (p k) (hp k) hq (hUV k) (hBR k) j).trans
    (hj j le_rfl).le⟩

end Path
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
