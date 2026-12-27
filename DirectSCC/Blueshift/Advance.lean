module

public import DirectSCC.Blueshift.Chain

/-! # Global endpoint variation from the true causal relation -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2


variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}


variable (R : ConvexNormalRegion g.D) {u : TangentBundle 𝓘(ℝ,E) M} {x y : ℝ → M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

/-- Strict endpoint inequality on a whole affinely parametrized geodesic.
Intermediate conjugate points and lack of a common exponential chart are allowed. -/
theorem advance_segment (hu : forward g u) (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hlt : s < t) : advance g u s t := by
  let I := Icc s t
  let U := fun R : ConvexNormalRegion g.D => {a : I | g.geo u a.1 ∈ R.region}
  have hc : Continuous (fun a : I => g.geo u a.1) := continuous_iff_continuousAt.mpr fun a =>
    (g.geo_cont (g.times_between hs ht a.2)).comp continuous_subtype_val.continuousAt
  have hU : ∀ R, IsOpen (U R) := fun R => R.isOpen_region.preimage hc
  have hcov : univ ⊆ ⋃ R, U R := by
    intro a _
    obtain ⟨chart,δ,atlas,_,_,sub,_,hW,_,⟨F⟩⟩ :=
      whitehead_convex_normal_neighborhood g.D g.reg (g.geo u a.1) isOpen_univ (mem_univ _)
    let R : ConvexNormalRegion g.D :=
      ⟨chart,Metric.ball (chart (g.geo u a.1)) δ,atlas,Metric.isOpen_ball,sub,F⟩
    exact mem_iUnion.mpr ⟨R,hW⟩
  obtain ⟨τ,h0,hmo,⟨m,hm⟩,hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hlt.le hU hcov
  have h1 : ∀ n : ℕ, (τ n).1 = s ∨ advance g u s (τ n).1 := by
    intro n
    induction n with
    | zero => exact Or.inl h0
    | succ n ih =>
      have le : (τ n).1 ≤ (τ (n+1)).1 := hmo (Nat.le_succ n)
      rcases le.eq_or_lt with he | hl
      · rw [← he]
        exact ih
      obtain ⟨R,hR⟩ := hstep n
      have hin : MapsTo (g.geo u) (uIcc (τ n).1 (τ (n+1)).1) R.region := by
        rw [uIcc_of_le le]
        intro z hz
        have hi : z ∈ I := ⟨(τ n).2.1.trans hz.1,hz.2.trans (τ (n+1)).2.2⟩
        exact hR (show (⟨z,hi⟩ : I) ∈ Icc (τ n) (τ (n+1)) from ⟨hz.1,hz.2⟩)
      have ha := g.times_between hs ht (τ n).2
      have hb := g.times_between hs ht (τ (n+1)).2
      have hs' := advance_small g R hu ha hb hl hin
      right
      rcases ih with he | he
      · rwa [he] at hs'
      exact advance_join g hu ha he hs'
  have hf := h1 m
  rw [hm m le_rfl] at hf
  exact hf.resolve_left hlt.ne'

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
