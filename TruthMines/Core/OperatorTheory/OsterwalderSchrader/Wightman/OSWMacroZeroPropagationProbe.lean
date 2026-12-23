module

public import Mathlib.Basic.Complex.Basic

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter Submodule
open scoped Topology

namespace OSWMacroZeroPropagation

/-- Suppose on each line in a spanning set of directions zero on a
neighborhood forces zero along the full line. Then zero on any
nonempty open set propagates to all macro coordinates. No loss of
spatially coincident spectators is needed. -/
theorem eq_zero_of_spanning_line_uniqueness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : span ℝ V=⊤) (f : E→ℂ)
    (hLine : ∀ x v,v∈V → (∀ᶠ s : ℝ in 𝓝 0, f (x+s • v)=0) → ∀ s : ℝ,f (x+s • v)=0)
    (hOpen : ∃ A : Set E, IsOpen A ∧ A.Nonempty ∧ A⊆{x|f x=0}) :
    ∀ x,f x=0 := by
  let Z : Set E := {x|f x=0}
  let U := interior Z
  have hU : IsOpen U := isOpen_interior
  obtain ⟨A,hA,⟨x₀,hx₀⟩,hAZ⟩ := hOpen
  have hxU : x₀∈U := interior_maximal hAZ hA hx₀
  have hMove (v : E) (hv : v∈V) (t : ℝ) (x : E) (hx : x∈U) : x+t • v∈U := by
    let T : E→E := fun z=>z-t • v
    have hT : Continuous T := continuous_id.sub continuous_const
    have hTZ : T ⁻¹' U⊆Z := by
      intro z hz
      let z₀ := T z
      have hz₀ : z₀∈U := hz
      have hc : Continuous (fun s : ℝ=>z₀+s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hb : z₀+(0:ℝ) • v∈U := by simpa using hz₀
      have ht : ∀ᶠ s : ℝ in 𝓝 0, z₀+s • v∈U :=
        (hc.tendsto 0).eventually (hU.mem_nhds hb)
      have hh := hLine z₀ v hv (ht.mono (fun s hs => show z₀+s • v∈Z from interior_subset hs)) t
      change f z=0
      simpa [z₀,T] using hh
    apply interior_maximal hTZ (hU.preimage hT)
    change x+t • v-t • v∈U
    simpa using hx
  have hAny (z : E) (hz : z∈span ℝ V) : ∀ x∈U, x+z∈U := by
    have hh (w : E) (hw : w∈span ℝ V) : ∀ (t : ℝ) (x : E), x∈U → x+t • w∈U := by
      induction hw using Submodule.span_induction with
      | mem v hv => exact hMove v hv
      | zero => intro t x hx; simpa using hx
      | add u v hSu hSv hu hv =>
        intro t x hx
        simpa only [smul_add,add_assoc] using hv t (x+t • u) (hu t x hx)
      | smul s v _ hv =>
        intro t x hx
        simpa only [smul_smul] using hv (t*s) x hx
    intro x hx
    simpa using hh z hz 1 x hx
  intro x
  have hz : x-x₀∈span ℝ V := by rw [hV]; exact mem_top
  have hx : x∈U := by simpa [add_comm x₀] using hAny (x-x₀) hz x₀ hxU
  exact (show x∈Z from interior_subset hx)

end OSWMacroZeroPropagation
