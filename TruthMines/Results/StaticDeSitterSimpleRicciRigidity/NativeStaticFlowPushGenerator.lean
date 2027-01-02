/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorFlowIsometry

/-! # The genuine native flow transports its own generator -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

namespace ParallelFlow
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N]
local notation "I₀" => 𝓘(ℝ,E)
variable {X : (p : N) → TangentSpace 𝓘(ℝ,E) p} (F : NativeMaximalFlow X)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N] in
theorem timeSlice_smoothAt {t : ℝ} {p : N} (ht : (t,p)∈F.domain) :
    ContMDiffAt I₀ I₀ ∞ (fun q=>F.flow t q) p := by
  have h := F.smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (s:=(fun q : N=>(t,q)) ⁻¹' F.domain) (fun _ h=>h)
  exact h.contMDiffAt ((F.open_domain.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N] in
theorem timeSlice_push_generator {t : ℝ} {p : N} (ht : (t,p)∈F.domain) :
    mfderiv I₀ I₀ (fun q=>F.flow t q) p (X p)=X (F.flow t p) := by
  let a := F.flow t p
  let D₀ : Set ℝ := {s | (s,p)∈F.domain}
  let D₁ : Set ℝ := {s | (s,a)∈F.domain}
  have hD₀ : IsOpen D₀ := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hD₁ : IsOpen D₁ := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have h0 : (0:ℝ)∈D₀ := F.zero_mem p
  have h1 : (0:ℝ)∈D₁ := F.zero_mem a
  have hEq : (fun q=>F.flow t q) ∘ (fun s=>F.flow s p) =ᶠ[𝓝 0] fun s=>F.flow s a := by
    filter_upwards [hD₀.mem_nhds h0,hD₁.mem_nhds h1] with s hs hs'
    have hts := (F.add_domain ht).mp hs'
    have hst : (s+t,p)∈F.domain := by rwa [add_comm]
    have hsT := (F.add_domain hs).mpr hst
    exact (F.add_value hs hsT).symm.trans (by
      rw [add_comm]; exact F.add_value ht hs')
  have hf := (timeSlice_smoothAt F ht).mdifferentiableAt (by simp)
  have hγ := ((F.trajectory_smooth p).contMDiffAt (hD₀.mem_nhds h0)).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ,ℝ) I₀ ((fun q=>F.flow t q) ∘ (fun s=>F.flow s p)) 0 (1:ℝ)=
      X a := by
    rw [hEq.mfderiv_eq]
    exact F.generator a
  have hd := mfderiv_comp (0:ℝ) (show MDifferentiableAt I₀ I₀ (fun q=>F.flow t q) (F.flow 0 p) by rw [F.initial]; exact hf) hγ
  have hh := congrArg (fun L=>L (1:ℝ)) hd
  change _=mfderiv I₀ I₀ (fun q=>F.flow t q) (F.flow 0 p)
    (mfderiv 𝓘(ℝ,ℝ) I₀ (fun s=>F.flow s p) 0 (1:ℝ)) at hh
  have hgen : mfderiv 𝓘(ℝ,ℝ) I₀ (fun s=>F.flow s p) 0 (1:ℝ)=X p := F.generator p
  rw [hgen,F.initial] at hh
  exact hh.symm.trans hc

end ParallelFlow
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
