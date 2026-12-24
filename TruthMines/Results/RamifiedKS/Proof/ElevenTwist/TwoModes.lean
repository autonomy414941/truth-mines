module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coupled
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.AffineMode

/-!
# Simultaneous displacement of the centers and computation of its normal derivative
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {h g : Germ ι} {H G : Ends ι} {r : ℂ}
  {N : Loops ι →L[ℂ] Loops ι} {c : ι → ℂ}

variable (a : Axes h g H G r)
include a

theorem two_modes (c : ι → ℂ) (N : Loops ι →L[ℂ] Loops ι) (hr : r ≠ 0) :
    ∃ u : Params → Loops ι × Loops ι, AnalyticAt ℂ u 0 ∧ u 0 = (vector r,0) ∧
      ∀ᶠ b in 𝓝 0, couple H G N (u b) = prescribed c r b := by
  obtain ⟨j,hj,h₀,he⟩ := coupled_inverse N a hr
  rw [← prescribed_zero c r] at hj he
  refine ⟨j ∘ prescribed c r,hj.comp (prescribed_analytic c r),?_,
    (prescribed_analytic c r).continuousAt.eventually he⟩
  rwa [Function.comp_apply,prescribed_zero]

theorem normal_change {u : Params → Loops ι × Loops ι} (hu : AnalyticAt ℂ u 0)
    (h₀ : u 0 = (vector r,0))
    (he : ∀ᶠ b in 𝓝 0, couple H G N (u b) = prescribed c r b) :
    HasFDerivAt (assemble G ∘ u) (seed c r) 0 := by
  have hg := assembled (fun i => (a i).right.1)
  have hk := coupled_analytic N a
  rw [← h₀] at hg hk
  have hd := hu.differentiableAt.hasFDerivAt
  have ht := hk.differentiableAt.hasFDerivAt.comp 0 hd
  have hw := hg.differentiableAt.hasFDerivAt.comp 0 hd
  have hv : fderiv ℂ (prescribed c r) 0 =
      (fderiv ℂ (couple H G N) (u 0)).comp (fderiv ℂ u 0) :=
    (ht.congr_of_eventuallyEq (EventuallyEq.symm he)).fderiv
  have eq : (fderiv ℂ (assemble G) (u 0)).comp (fderiv ℂ u 0) = seed c r := by
    apply ContinuousLinearMap.ext
    intro v
    have h' := prescribed_derivative c r v
    rw [hv,ContinuousLinearMap.comp_apply,h₀,← Prod.eta (fderiv ℂ u 0 v),
      coupled_derivative N a] at h'
    rw [ContinuousLinearMap.comp_apply,h₀,← Prod.eta (fderiv ℂ u 0 v),bottom_differential a]
    exact congrArg Prod.snd h'
  rw [eq] at hw
  exact hw

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
