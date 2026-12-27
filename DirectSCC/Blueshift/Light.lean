module

public import DirectSCC.Blueshift.Advance
public import DirectSCC.Flow.Distance

/-! # A genuine null signal at every nontrivial causal frontier pair -/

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

lemma timepath (hu : forward g u) (ht : 1 ∈ g.times u)
    (hv : g.G.form u.1 u.2 u.2 < 0) : g.T.Chronological u.1 (g.geo u 1) := by
  have hc : g.T.FutureTimelikeAt u.1 u.2 :=
    ⟨hv,g.G.pair_neg_of_future (g.T.timelike _) (g.T.timelike _) (g.T.timelike _) hu.1 hu.2⟩
  let P := g.piece (g.time0 u) ht zero_lt_one
  have hf : P.IsFutureTimelike g.T :=
    (geodesic_future_timelike g.D g.reg g.T g.met u hc).mono
      (g.times_between (g.time0 u) ht)
  have hh : g.T.Chronological (g.geo u 0) (g.geo u 1) := Relation.TransGen.single ⟨P,hf⟩
  rwa [g.base_eq] at hh

lemma null_path (h : g.GH) {p q : M} (hc : g.T.Causal p q)
    (ht : ¬g.T.Chronological p q) (hne : p ≠ q) :
    ∃ v : E, let ξ : TM := TotalSpace.mk' E p v
             forward g ξ ∧ 1 ∈ g.times ξ ∧ g.G.form p v v = 0 ∧ g.geo ξ 1 = q := by
  obtain ⟨P,hP,hm⟩ := global_chain_maximum h.1 g.reg g.met g.tor hc (h.2 p q)
  rcases maximal_affine_chain_single g.reg g.met g.tor P hP hm with hh | ⟨c,hc,hg,_⟩
  · exact (hne hh.1).elim
  let a := c.finish - c.start
  have ha := sub_pos.mpr c.ordered
  let d := c.affineReparam a c.start ha
  have hdC : d.IsFutureCausal g.T := c.affineReparam_causal hc _ _ ha
  have hdG : d.IsAffineGeodesic g.D := c.affineReparam_geodesic hg _ _ ha
  have h0 : d.start = 0 := by simp [d,SmoothCurvePiece.affineReparam]
  have h1 : d.finish = 1 := div_self ha.ne'
  let v : E := curveVelocity (I := I₀) d.curve d.start
  let ξ : TM := TotalSpace.mk' E p v
  have hf : forward g ξ := by
    let F : M → Prop := fun x => forward g (TotalSpace.mk' E x v)
    change F p
    rw [←d.start_eq]
    exact hdC d.start (left_mem_Icc.mpr d.ordered.le)
  have hi : tangentLift (E := E) d.curve 0 = ξ := by
    rw [←h0]
    exact TotalSpace.ext d.start_eq (heq_of_eq (rfl : v = v))
  obtain ⟨α,β,hα,hβ,hγ⟩ := hdG
  rw [h0] at hα
  rw [h1] at hβ
  have hh := maximalGeodesic_maximal g.D g.reg ξ isOpen_Ioo ordConnected_Ioo
    (show 0 ∈ Ioo α β from ⟨hα,zero_lt_one.trans hβ⟩) hγ hi
  have hm : (1:ℝ) ∈ Ioo α β := ⟨hα.trans zero_lt_one,hβ⟩
  have he : g.geo ξ 1 = q := (hh.2 hm).trans (h1 ▸ d.finish_eq)
  refine ⟨v,hf,hh.1 hm,le_antisymm hf.1.1 (le_of_not_gt ?_),he⟩
  intro hlt
  exact ht (he ▸ timepath g hf (hh.1 hm) hlt)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
