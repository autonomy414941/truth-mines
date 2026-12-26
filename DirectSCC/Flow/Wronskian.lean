module

public import DirectSCC.Flow.Tidal

/-! # Zero Wronskian and the radial component of the shape operator -/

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

lemma form_symm (ξ : TM) (s : ℝ) (x y : E) : g.form ξ s x y = g.form ξ s y x :=
  g.G.symmetric _ _ _

lemma J_zero (ξ : TM) (v : E) : g.J ξ v 0 = 0 := (g.leg_spec ξ v).2.1

lemma wronskian (hv : g.RicciFlat) (ht : t ∈ g.times ξ) (v w : E) :
    g.form ξ t (g.J ξ v t) (g.K ξ w t) = g.form ξ t (g.J ξ w t) (g.K ξ v t) := by
  let C := fun v w s => g.form ξ s (g.J ξ v s) (g.K ξ w s)
  have hr (s : ℝ) (hs : s ∈ g.times ξ) :
      HasDerivAt (fun z => C v w z - C w v z) 0 s := by
    have h := (g.rate_JK hs v w).sub (g.rate_JK hs w v)
    rw [g.tidal_symm hv ξ s (g.J ξ v s),g.form_symm ξ s (g.K ξ v s),sub_self] at h
    exact h
  have he := (geodesicTimeDomain_open g.D g.reg ξ).is_const_of_deriv_eq_zero
    (geodesicTimeDomain_interval g.D g.reg ξ).isPreconnected
    (fun s hs => (hr s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hr s hs).deriv) ht (g.time0 ξ)
  simp only [C,g.J_zero,map_zero,zero_apply,sub_self] at he
  exact sub_eq_zero.mp he

lemma tangential (ht : t ∈ g.times ξ) (hz : t ≠ 0) (v : E) :
    g.form ξ t (g.U ξ t) (g.K ξ v t) =
      t⁻¹ * g.form ξ t (g.U ξ t) (g.J ξ v t) := by
  have h := jacobi_tangential_affine _ g.D g.reg g.tor g.met
    (maximalGeodesic_spec g.D g.reg ξ).1 (geodesicTimeDomain_open g.D g.reg ξ)
    (geodesicTimeDomain_interval g.D g.reg ξ) (g.leg_spec ξ v).1 ht (g.time0 ξ)
  change g.form ξ 0 (g.J ξ v 0) (g.U ξ 0) =
    g.form ξ t (g.J ξ v t) (g.U ξ t) +
      (0-t) * g.form ξ t (g.K ξ v t) (g.U ξ t) at h
  rw [g.J_zero,map_zero,zero_apply] at h
  rw [g.form_symm ξ t (g.U ξ t),g.form_symm ξ t (g.U ξ t)]
  field_simp
  linarith only [h]

lemma velocity_neg (ho : g.Optimal ξ) (ht : t ∈ g.times ξ) :
    g.form ξ t (g.U ξ t) (g.U ξ t) < 0 :=
  (geodesic_energy g.D g.reg g.met ξ ht).trans_lt ho.future.1

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
