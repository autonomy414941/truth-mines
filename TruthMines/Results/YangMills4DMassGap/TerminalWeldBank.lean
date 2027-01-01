/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalWeldCompactness

/-! The verified common terminal kernel bank gives the required
positive L1 precompactness on every fixed pair of actual tori.
The extraction is applied to every subsequence, never to a single
preferred UV trajectory. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {I J : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
  {Ls : J → Bool → Fin 4 → ℕ} [∀ p b d, NeZero (Ls p b d)]

def bankDensityPair (D : ∀ p b, TorusData X (Ls p b)) (K : KernelBank X) (p : J)
    (hb : ∀ b q V, ‖(D p b).polymerKernel K q V‖ ≤ ‖(D p b).z q‖)
    (hpos : ∀ b, ∀ᵐ V ∂configHaar 2 (Ls p b), 0≤(D p b).density K V) :
    DensityPair (configHaar 2 (Ls p false)) (configHaar 2 (Ls p true)) :=
  ⟨(D p false).density K,(D p true).density K,
    (D p false).density_integrable K,(D p true).density_integrable K,
    (D p false).partition_pos K (hb false) (hpos false),
    (D p true).partition_pos K (hb true) (hpos true)⟩

theorem bankDensityPair_defect (D : ∀ p b, TorusData X (Ls p b)) (K : KernelBank X) (p : J)
    (hb : ∀ b q V, ‖(D p b).polymerKernel K q V‖ ≤ ‖(D p b).z q‖)
    (hpos : ∀ b, ∀ᵐ V ∂configHaar 2 (Ls p b), 0≤(D p b).density K V) :
    (bankDensityPair D K p hb hpos).defect = terminalLogDefect D K p := rfl

variable [Countable I] [∀ i, CompactSpace (X i)]

theorem bankDensityPairs_precompact
    (D : ∀ p b, TorusData X (Ls p b)) (K : ℕ → KernelBank X)
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ‖K n i‖ ≤ M)
    (he : ∀ i, Equicontinuous ((↑) : (range (fun n => K n i)) → X i → ℝ))
    (hbound : ∀ n p b q V, ‖(D p b).polymerKernel (K n) q V‖ ≤ ‖(D p b).z q‖)
    (hnonneg : ∀ n p b, ∀ᵐ V ∂configHaar 2 (Ls p b), 0 ≤ (D p b).density (K n) V)
    (hdefect : ∀ n p, 0 ≤ terminalLogDefect D (K n) p) (p : J) :
    SimultaneousPrecompact (fun n=>bankDensityPair D (K n) p (hbound n p) (hnonneg n p)) := by
  intro φ hφ
  let K' := fun n=>K (φ n)
  have hb' (i : I) : ∃ M : ℝ,∀ n,‖K' n i‖≤M := by
    obtain ⟨M,hM⟩:=hb i
    exact ⟨M,fun n=>hM (φ n)⟩
  have he' (i : I) : Equicontinuous ((↑) : (range (fun n => K' n i)) → X i → ℝ) := by
    let f : range (fun n=>K' n i) → range (fun n=>K n i) :=
      fun q=>⟨q.1,by obtain ⟨n,hn⟩:=q.2;exact ⟨φ n,hn⟩⟩
    exact (he i).comp f
  obtain ⟨ψ,Kl,hψ,_,_,hlim,_⟩ := terminal_precompactness D K' hb' he'
    (fun n=>hbound (φ n)) (fun n=>hnonneg (φ n)) (fun n=>hdefect (φ n))
  let P : DensityPair (configHaar 2 (Ls p false)) (configHaar 2 (Ls p true)) :=
    ⟨(D p false).density Kl,(D p true).density Kl,
      (D p false).density_integrable Kl,(D p true).density_integrable Kl,
      (hlim p false).2.2.1,(hlim p true).2.2.1⟩
  exact ⟨ψ,P,hψ,(hlim p false).2.1,(hlim p true).2.1⟩

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
