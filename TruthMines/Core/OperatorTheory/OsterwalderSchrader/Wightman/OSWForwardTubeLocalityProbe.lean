import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeBoundarySupportProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum

noncomputable section
open Set MeasureTheory
open scoped SchwartzMap

namespace OSWForwardTubeLocality
open OSWForwardTubeBoundarySupport OSWChronologicalLocalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local vanishing of a tempered distribution implies vanishing on
the whole complement of its support. Reuse the very same finite
localization and compact-test approximation as for the original OS
real density; no choice of partition remains in the result. -/
theorem tempered_vanishes_off_support (T : 𝓢(E,ℂ)→L[ℂ]ℂ) :
    Distribution.IsVanishingOn (fun f : 𝓢(E,ℂ)=>T f)
      (Distribution.dsupport (fun f : 𝓢(E,ℂ)=>T f))ᶜ := by
  apply vanishing_from_compact_tests T
  intro f hf hsubset
  have hloc : ∀ x ∈ (Distribution.dsupport (fun f : 𝓢(E,ℂ)=>T f))ᶜ,
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ g : 𝓢(E,ℂ),
        tsupport (g:E→ℂ) ⊆ V →
        Integrable (fun z => (0:ℂ)*g z) (0 : Measure E) ∧
        T g = ∫ z, (0:ℂ)*g z ∂(0 : Measure E) := by
    intro x hx
    obtain ⟨U,hU,ho,hxU⟩ := (Distribution.notMem_dsupport_iff (f:=fun f : 𝓢(E,ℂ)=>T f) x).mp hx
    refine ⟨U,ho,hxU,fun g hg=>⟨?_,?_⟩⟩
    · simp
    · simpa using hU g hg
  have h := tested_density_on_compact_support (μ:=(0:Measure E))
    (K:=fun _=>(0:ℂ)) f hf hsubset hloc
  simpa using h.2

/-- Pairing is determined by the germ of a test near the actual closed
support; this is the cut-independence used in the Fourier–Laplace tube. -/
theorem tempered_congr_near_support (T : 𝓢(E,ℂ)→L[ℂ]ℂ) {U : Set E}
    (hU : IsOpen U) (hS : Distribution.dsupport (fun f : 𝓢(E,ℂ)=>T f) ⊆ U)
    {f g : 𝓢(E,ℂ)} (h : EqOn (f:E→ℂ) (g:E→ℂ) U) : T f=T g := by
  have hs : tsupport ((f-g : 𝓢(E,ℂ)):E→ℂ) ⊆ Uᶜ := by
    apply closure_minimal _ hU.isClosed_compl
    intro x hx
    by_contra h'
    have hxU : x∈U := by simpa using h'
    exact hx (show f x-g x=0 by rw [h hxU,sub_self])
  have hz := tempered_vanishes_off_support T (f-g) (hs.trans (compl_subset_compl.mpr hS))
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

#print axioms tempered_vanishes_off_support
#print axioms tempered_congr_near_support
end OSWForwardTubeLocality
