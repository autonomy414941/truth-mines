/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Piecewise

/-! # Finite-order jet gluing on closed sets

The reflection extension needed for a transverse boundary flow
matches all genuine one-sided derivatives of the chosen finite
order. The closed-seam gluing step uses the actual Taylor series
within each closed set and the native union rule for derivatives. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common finite Taylor series on two closed domains is a true
Taylor series on their union, including their intersection. -/
theorem closedTaylor_union {k : ℕ} {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    {f : E→F} {p : E→FormalMultilinearSeries ℝ E F}
    (h₁ : HasFTaylorSeriesUpToOn k f p s) (h₂ : HasFTaylorSeriesUpToOn k f p t) :
    HasFTaylorSeriesUpToOn k f p (s∪t) := by
  constructor
  · intro x hx
    rcases hx with h|h
    · exact h₁.zero_eq x h
    · exact h₂.zero_eq x h
  · intro m hm x hx
    have hS : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft s x := by
      by_cases h : x∈s
      · exact h₁.fderivWithin m hm x h
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])
    have hT : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft t x := by
      by_cases h : x∈t
      · exact h₂.fderivWithin m hm x h
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [ht.closure_eq])
    exact hS.union hT
  · intro m hm
    exact (h₁.cont m hm).union_of_isClosed (h₂.cont m hm) hs ht

/-- Genuine finite-order gluing when the actual iterated derivatives
of the two sides, not just their values, agree on the closed seam. -/
theorem contDiffOn_closed_jet_glue {k : ℕ} {s t : Set E}
    (hs : IsClosed s) (ht : IsClosed t) (hds : UniqueDiffOn ℝ s) (hdt : UniqueDiffOn ℝ t)
    (f g : E→F) (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g t)
    (hj : ∀ m≤k,∀ x∈s∩t,iteratedFDerivWithin ℝ m f s x=iteratedFDerivWithin ℝ m g t x) :
    ∃ h : E→F, EqOn h f s ∧ EqOn h g t ∧ ContDiffOn ℝ k h (s∪t) := by
  classical
  let h := s.piecewise f g
  let p := s.piecewise (ftaylorSeriesWithin ℝ f s) (ftaylorSeriesWithin ℝ g t)
  have hfs : EqOn h f s := fun x hx=>ite_eq_left hx
  have hgt : EqOn h g t := by
    intro x hx
    by_cases hx' : x∈s
    · have he := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0=>E) F=>L 0)
        (hj 0 (Nat.zero_le k) x ⟨hx',hx⟩)
      simpa [h,Set.piecewise,hx',iteratedFDerivWithin_zero_apply] using he
    · exact ite_eq_right hx'
  have hsJ : ∀ m : ℕ,m≤(k : ℕ∞ω)→EqOn ((ftaylorSeriesWithin ℝ f s) · m) (p · m) s := by
    intro m hm x hx
    simp [p,hx]
  have htJ : ∀ m : ℕ,m≤(k : ℕ∞ω)→EqOn ((ftaylorSeriesWithin ℝ g t) · m) (p · m) t := by
    intro m hm x hx
    by_cases hx' : x∈s
    · have hm' : m≤k := by exact_mod_cast hm
      have he := hj m hm' x ⟨hx',hx⟩
      simpa [p,hx',ftaylorSeriesWithin] using he.symm
    · simp [p,hx']
  have h₁ := ((hf.ftaylorSeriesWithin hds).congr hfs).congr_series hsJ
  have h₂ := ((hg.ftaylorSeriesWithin hdt).congr hgt).congr_series htJ
  exact ⟨h,hfs,hgt,(closedTaylor_union hs ht h₁ h₂).contDiffOn⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
