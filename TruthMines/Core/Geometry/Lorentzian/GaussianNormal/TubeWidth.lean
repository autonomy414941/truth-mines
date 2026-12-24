module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! # Smooth positive widths of open tubes

A smooth partition of unity chooses a positive time width along the entire
zero section, even when the spatial manifold is noncompact.
-/

@[expose] public noncomputable section
open Filter Set Metric
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [T2Space S] [SecondCountableTopology S]

/-- A smooth positive width selects an open tube in any open neighborhood
of the zero section; no uniform-radius assumption is made on a
noncompact hypersurface. -/
theorem exists_smoothTubeWidth {U : Set (ℝ × S)} (oU : IsOpen U)
    (zeroU : ∀ s : S, (0,s) ∈ U) :
    ∃ δ : S → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ δ ∧ (∀ s, 0 < δ s) ∧
      {z : ℝ × S | |z.1| < δ z.2} ⊆ U := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace X S
  let admissible (s : S) : Set ℝ := {r | 0 < r ∧ ∀ t : ℝ, |t| < r → (t,s) ∈ U}
  have mono (s : S) {r q : ℝ} (hq : q ∈ admissible s) (hr : 0 < r) (hle : r ≤ q) :
      r ∈ admissible s := ⟨hr,fun t ht => hq.2 t (ht.trans_le hle)⟩
  have cv (s : S) : Convex ℝ (admissible s) := by
    intro r hr q hq a b ha hb hab
    change a*r+b*q ∈ admissible s
    have hpos : 0 < a*r+b*q := by
      rcases (lt_or_eq_of_le ha) with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hr.1) (mul_nonneg hb hq.1.le)
      · have hb' : b = 1 := by linarith
        simp [← h,hb',hq.1]
    rcases le_total r q with h | h
    · apply mono s hq hpos
      nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
    · apply mono s hr hpos
      nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
  have localC (s : S) : ∃ r : ℝ, ∀ᶠ q in 𝓝 s, r ∈ admissible q := by
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (oU.mem_nhds (zeroU s))
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hA
    refine ⟨r,?_⟩
    filter_upwards [hB] with q hq
    refine ⟨hr,fun t ht => hAB ⟨hsub ?_,hq⟩⟩
    simpa [Real.dist_eq] using ht
  obtain ⟨δ,hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ,X) (n := ⊤) cv localC
  exact ⟨δ,δ.contMDiff,fun s => (hδ s).1,fun z hz => (hδ z.2).2 z.1 hz⟩

end TruthMines.Core.Geometry.Lorentzian
