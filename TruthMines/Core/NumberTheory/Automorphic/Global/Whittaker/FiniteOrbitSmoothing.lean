/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Induction.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FiniteWhittakerMultiplier
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Smooth vectors near every vector for the actual finite-place action

Compact-open averaging is performed in a complete normed space with
a strongly continuous action. It remains in the closed linear span
of the original local orbit, so all closed conditions at the other
places are preserved.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {J E : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [T2Space J] [TotallyDisconnectedSpace J]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A strongly continuous genuine local representation admits compact-open
averages arbitrarily near every vector, in the closed span of its own
orbit. In particular the averaged vector is algebraically smooth. -/
theorem exists_compactOpen_average_near
    (ρ : J→*(E→L[ℂ] E)) (hρ : ∀ x,Continuous fun g=>ρ g x)
    (K : Subgroup J) (hKc : IsCompact (K:Set J)) (hKo : IsOpen (K:Set J))
    (x : E) {ε : ℝ} (hε : 0<ε) :
    ∃ y : E,(∀ᶠ g : J in 𝓝 1,ρ g y=y) ∧ ‖y-x‖<ε ∧
      ∀ S : ClosedSubmodule ℂ E,(∀ g : J,ρ g x∈S)→y∈S := by
  let U := {g : J|‖ρ g x-x‖<ε/2}
  have hU : U∈𝓝 (1:J) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt ((hρ x).sub continuous_const).norm continuous_const
    · change ‖ρ 1 x-x‖<ε/2
      rw [map_one]; simp [hε]
  obtain ⟨L,hLo,hLc,hLU⟩ :=
    TruthMines.Core.NumberTheory.Automorphic.exists_small_compactOpenSubgroup K hKc hKo hU
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts L)
  let _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f (k : L) := ρ k.val x
  have hf : Continuous f := (hρ x).comp continuous_subtype_val
  have hi : Integrable f μ := by
    simpa only [integrableOn_univ] using
      (hf.continuousOn.integrableOn_compact (μ:=μ) isCompact_univ)
  let y := ∫ k,f k ∂μ
  have hfix (k : L) : ρ k.val y=y := by
    rw [show ρ k.val y=∫ h,ρ k.val (f h) ∂μ from
      ((ρ k.val).integral_comp_comm hi).symm]
    have he (h : L) : ρ k.val (f h)=f (k*h) := by
      change ρ k.val (ρ h.val x)=ρ (k.val*h.val) x
      rw [map_mul]; rfl
    simp only [he,integral_mul_left_eq_self,y]
  refine ⟨y,?_,?_,?_⟩
  · filter_upwards [hLo.mem_nhds L.one_mem] with g hg
    exact hfix ⟨g,hg⟩
  · have hb := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun k : L=>f k-x)
        (Eventually.of_forall fun k=>(hLU k.property).le)
    have he : (∫ k,f k-x ∂μ)=y-x := by
      rw [integral_sub hi (integrable_const x),integral_const]
      simp [y]
    rw [he] at hb
    exact (show ‖y-x‖≤ε/2 by simpa using hb).trans_lt (by linarith)
  · intro S hS
    have hc : Convex ℝ (S : Set E) := (S.toSubmodule.restrictScalars ℝ).convex
    exact hc.integral_mem S.isClosed (Eventually.of_forall fun k=>hS k.val) hi

end TruthMines.Core.NumberTheory.Automorphic.Global
end
