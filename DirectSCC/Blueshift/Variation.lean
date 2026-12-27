module

public import DirectSCC.Blueshift.Pairing
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Two moving endpoints of a normal segment -/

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


lemma diagonal {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableAt ℝ f (0,0))
    (hx : HasDerivAt (fun z : ℝ => f (z,0)) a 0)
    (hy : HasDerivAt (fun z : ℝ => f (0,z)) b 0) :
    HasDerivAt (fun z : ℝ => f (z,z)) (a + b) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hz := hasDerivAt_const (0:ℝ) (0:ℝ)
  have ha := hx.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hi.prodMk hz) rfl)
  have hb := hy.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hz.prodMk hi) rfl)
  rw [ha,hb,← map_add]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hi.prodMk hi) rfl).congr_deriv (by simp)

lemma increase {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (ha : 0 < a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 < f s := by
  filter_upwards [self_mem_nhdsWithin, hf.tendsto_slope_zero_right.eventually
    (lt_mem_nhds ha)] with z hz he
  change 0 < z⁻¹ • (f (0+z) - f 0) at he
  simp only [smul_eq_mul,zero_add] at he
  exact sub_pos.mp (pos_of_mul_pos_right he (inv_pos.mpr (show 0 < z from hz)).le)

variable (R : ConvexNormalRegion g.D) {u : TangentBundle 𝓘(ℝ,E) M} {x y : ℝ → M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

lemma two_rate (hs : s ∈ g.times u) (ht : t ∈ g.times u)
    (hin : MapsTo (g.geo u) (uIcc s t) R.region)
    (hx : ContMDiffAt Iᵣ I₀ ∞ x 0) (hy : ContMDiffAt Iᵣ I₀ ∞ y 0)
    (he : x 0 = g.geo u s) (hf : y 0 = g.geo u t) :
    HasDerivAt (fun a => world g R (x a) (y a))
      ((t-s) * (mom g u s (curveVelocity (I := I₀) x 0) -
        mom g u t (curveVelocity (I := I₀) y 0))) 0 := by
  have hp : x 0 ∈ R.region := he.symm ▸ hin left_mem_uIcc
  have hq : y 0 ∈ R.region := hf.symm ▸ hin right_mem_uIcc
  have ha : HasDerivAt (fun a => world g R (x a) (y 0))
      (-(s-t) * mom g u s (curveVelocity (I := I₀) x 0)) 0 := by
    refine (world_rate g R ht hs (uIcc_comm s t ▸ hin) hx he).congr_of_eventuallyEq ?_
    filter_upwards [hx.continuousAt.eventually (R.isOpen_region.eventually_mem hp)] with z hz
    rw [world_flip g R hz hq,hf]
  have hb : HasDerivAt (fun a => world g R (x 0) (y a))
      (-(t-s) * mom g u t (curveVelocity (I := I₀) y 0)) 0 := by
    rw [he]
    exact world_rate g R hs ht hin hy hf
  exact (diagonal (world_smooth g R hx hy hp hq) ha hb).congr_deriv (by ring)

omit [T2Space M] in
lemma ambient {U : Set M} {p q : M} (T : TimeOrientation g.G)
    (h : T.CausalWithin U p q) : T.Causal p q := by
  obtain ⟨_,hh⟩ := h
  induction hh with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    obtain ⟨c,hc,_⟩ := e
    exact Relation.ReflTransGen.tail ih ⟨c,hc⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
