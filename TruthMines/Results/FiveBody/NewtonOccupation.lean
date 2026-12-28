module

public import TruthMines.Results.FiveBody.NewtonField
public import TruthMines.Results.FiveBody.VolumeFlow

/-!
# Position-velocity occupation for the Newtonian N-body problem

Collision-free compact segments automatically supply the local constants
needed for convergence of the measure-preserving approximation. No
uniform lower bound across different initial points is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

abbrev FullPhase (ι : Type*) := Config ι × Config ι

structure Regular (m : ι → ℝ) (q u : ℝ → Config ι) (I : Set ℝ) : Prop where
  position : ∀ t ∈ I, HasDerivAt q (u t) t
  velocity : ∀ t ∈ I, HasDerivAt u (force m (q t)) t
  free : ∀ t ∈ I, Function.Injective (q t)

variable {m : ι → ℝ} {q u : ℝ → Config ι} {T : ℝ}

lemma Regular.mono {s t : Set ℝ} (h : Regular m q u t) (hst : s ⊆ t) :
    Regular m q u s :=
  ⟨fun _ ht => h.position _ (hst ht), fun _ ht => h.velocity _ (hst ht),
    fun _ ht => h.free _ (hst ht)⟩

lemma Regular.uniform_gap (hT : 0 ≤ T) (h : Regular m q u (Icc 0 T)) :
    ∃ d > 0, ∀ t ∈ Icc 0 T, Separated d (q t) := by
  have hc : ContinuousOn q (Icc 0 T) :=
    fun t ht => (h.position t ht).continuousAt.continuousWithinAt
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      ∀ t ∈ Icc 0 T, d ≤ ‖q t j - q t i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    have hu : ContinuousOn (fun t => ‖q t j - q t i‖) (Icc 0 T) :=
      (((continuous_apply j).comp_continuousOn hc).sub
        ((continuous_apply i).comp_continuousOn hc)).norm
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hu
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr ((h.free t ht).ne (Ne.symm hij)))
    filter_upwards [(eventually_lt_nhds hh).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with d hd
    exact fun _ s hs => hd.le.trans ((isMinOn_iff.mp hm) s hs)
  obtain ⟨d,h₀,hd⟩ := (eventually_mem_nhdsWithin.and he).exists
  exact ⟨d,h₀,fun t ht i j hij => hd i j hij t ht⟩

lemma Regular.segment (hm : ∀ i, 0 < m i) (hT : 0 ≤ T) (h : Regular m q u (Icc 0 T)) :
    ∃ A r, Splitting.Segment (force m) q u T A r := by
  obtain ⟨d,hd,hs⟩ := h.uniform_gap hT
  have hc : ContinuousOn u (Icc 0 T) :=
    fun t ht => (h.velocity t ht).continuousAt.continuousWithinAt
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := ∑ i, m i
  let A := max (max 1 V) (max (M/d^2) (M*(44/d^3)))
  refine ⟨A,d/4,?_,by positivity,h.position,h.velocity,?_,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact fun t ht => (hV t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact fun t ht => (force_bound hm hd (hs t ht)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro t ht y hy
    exact (force_variation hm hd (hs t ht) hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

set_option synthInstance.maxSize 512 in
/-- The expected occupation bound on the full phase space. It applies
also when s is defined by existence of a suitable stopping segment. -/
theorem newton_occupation (hm : ∀ i, 0 < m i) {G : FullPhase ι → ENNReal}
    (hG : Measurable G) {c : ENNReal} {s : Set (FullPhase ι)}
    (hs : ∀ z ∈ s, ∃ (τ : ℝ) (x v : ℝ → Config ι), τ ∈ Icc 0 T ∧ (x 0,v 0) = z ∧
      Regular m x v (Icc 0 τ) ∧ c ≤ ∫⁻ t in Icc 0 τ, G (x t,v t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  apply Splitting.occupation (measurable_force m) hG
  intro z hz
  obtain ⟨τ,x,v,ht,he,hr,hc⟩ := hs z hz
  obtain ⟨A,r,h⟩ := hr.segment hm ht.1
  exact ⟨τ,A,r,x,v,ht.2,he,h,hc⟩

end TruthMines.FiveBody
