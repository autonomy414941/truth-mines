module

public import DirectSCC.Flow.Leg
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-! # Vacuum tidal operator and the evolution of the Jacobi pairings -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

open CurvatureOperator
variable {ξ : TangentBundle 𝓘(ℝ,E) M}

def RicciFlat : Prop := ∀ p, ricciTensor g.D g.reg g.tor p = 0

abbrev U (ξ : TM) (s : ℝ) : E := curveVelocity (I := I₀) (g.geo ξ) s
abbrev form (ξ : TM) (s : ℝ) : Form E := g.G.form (g.geo ξ s)
abbrev J (ξ : TM) (v : E) (s : ℝ) : E := g.leg ξ v s
abbrev K (ξ : TM) (v : E) (s : ℝ) : E := alongRate g.D (g.geo ξ) (g.leg ξ v) s

def tidal (ξ : TM) (s : ℝ) : Module.End ℝ E :=
  let R := curvatureTensor g.D g.reg g.tor (g.geo ξ s)
  ((R.flip (g.U ξ s)).flip (g.U ξ s)).toLinearMap

lemma trace_zero (hv : g.RicciFlat) (ξ : TM) (s : ℝ) :
    LinearMap.trace ℝ E (g.tidal ξ s) = 0 := by
  change ricciTensor g.D g.reg g.tor (g.geo ξ s) (g.U ξ s) (g.U ξ s) = _
  rw [hv (g.geo ξ s),zero_apply,zero_apply]

lemma tidal_symm (hv : g.RicciFlat) (ξ : TM) (s : ℝ) (x y : E) :
    g.form ξ s x (g.tidal ξ s y) = g.form ξ s y (g.tidal ξ s x) := by
  let p := g.geo ξ s
  let a := g.U ξ s
  let R := loweredRiemann g.G.toPseudoRiemannianMetric g.D g.reg g.tor p
  have hw := loweredRiemann_isWeylAt g.G g.D g.reg g.tor g.met p (hv p)
  have hs : R.eval a x y a = -R.eval a x a y :=
    curvatureTensor_metric_skew _ g.D g.met g.reg g.tor p a x y a
  have h : R.eval y a a x = R.eval x a a y := by
    rw [hw.exchange_pairs y a a x,hs,hw.alternating_first a x,neg_neg]
  exact (g.G.symmetric p _ _).trans (h.trans (g.G.symmetric p _ _))

lemma smooth_geo (ht : t ∈ g.times ξ) : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ (g.geo ξ) t :=
  (maximalGeodesic_spec g.D g.reg ξ).1.1.contMDiffAt
    ((geodesicTimeDomain_open g.D g.reg ξ).mem_nhds ht)

lemma smooth_leg (ht : t ∈ g.times ξ) (v : E) :
    SmoothAt (g.geo ξ) (g.leg ξ v) t :=
  (g.leg_spec ξ v).1.1.contMDiffAt ((geodesicTimeDomain_open g.D g.reg ξ).mem_nhds ht)

lemma rate_JJ (ht : t ∈ g.times ξ) (v w : E) :
    HasDerivAt (fun s => g.form ξ s (g.J ξ v s) (g.J ξ w s))
      (g.form ξ t (g.K ξ v t) (g.J ξ w t) + g.form ξ t (g.J ξ v t) (g.K ξ w t)) t :=
  metric_along_deriv _ g.D g.met (g.smooth_geo ht) (g.smooth_leg ht v) (g.smooth_leg ht w)

lemma rate_JK (ht : t ∈ g.times ξ) (v w : E) :
    HasDerivAt (fun s => g.form ξ s (g.J ξ v s) (g.K ξ w s))
      (g.form ξ t (g.K ξ v t) (g.K ξ w t) -
        g.form ξ t (g.J ξ v t) (g.tidal ξ t (g.J ξ w t))) t := by
  have ho := geodesicTimeDomain_open g.D g.reg ξ
  have hK := alongRate_smoothOn g.D g.reg ho (maximalGeodesic_spec g.D g.reg ξ).1.1
    (g.leg_spec ξ w).1.1
  have h := metric_along_deriv _ g.D g.met (g.smooth_geo ht) (g.smooth_leg ht v)
    (hK.contMDiffAt (ho.mem_nhds ht))
  have e := (g.leg_spec ξ w).1.2 t ht
  unfold jacobiForce at e
  rw [add_eq_zero_iff_eq_neg] at e
  rw [e,map_neg,←sub_eq_add_neg] at h
  exact h

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
