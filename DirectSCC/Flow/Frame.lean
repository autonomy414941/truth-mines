module

public import DirectSCC.Flow.Wronskian
public import DirectSCC.Flow.Regular
public import DirectSCC.Flow.Signed

/-! # The shape endomorphism of a timelike geodesic fan -/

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
variable {e : Module.Basis (Fin 4) ℝ E}

lemma frame_exists (e : Module.Basis (Fin 4) ℝ E) (ho : g.Optimal ξ)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ b : Module.Basis (Fin 4) ℝ E, ∀ i, b i = g.J ξ (e i) t := by
  let Y : E →L[ℝ] E := mfderiv I₀ I₀ (g.exp ξ.1) (t • (ξ.2 : E))
  have hy : Injective Y := g.regular_inside ho ht
  let X : Module.End ℝ E := t • Y.toLinearMap
  have hi : Injective X := fun x y he => hy (smul_right_injective E ht.1.ne' he)
  let A := LinearEquiv.ofBijective X ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.map A,fun i => ?_⟩
  rw [Module.Basis.map_apply]
  have hu := g.opt_times ho (Ioo_subset_Icc_self ht)
  change t • Y (e i) = (g.leg ξ (e i) t : E)
  rw [g.leg_eq hu, ← map_smul]
  rfl

/-- The pairings in one instantaneous Jacobi basis determine the
adjoint symmetry and the radial eigenvalue on all tangent vectors. -/
lemma shape_symm (hv : g.RicciFlat) (ht : t ∈ g.times ξ)
    {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    {S : Module.End ℝ E} (hS : ∀ i, S (b i) = g.K ξ (e i) t) :
    ∀ x y, g.form ξ t x (S y) = g.form ξ t y (S x) := by
  have he (i j : Fin 4) : g.form ξ t (b i) (S (b j)) = g.form ξ t (b j) (S (b i)) := by
    rw [hS,hS,hb,hb]
    exact g.wronskian hv ht _ _
  have hh (i : Fin 4) (x : E) :
      g.form ξ t (b i) (S x) = g.form ξ t x (S (b i)) := by
    rw [←b.sum_repr x]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he i]
  intro x y
  rw [←b.sum_repr x]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hh]

lemma shape_row (ht : t ∈ g.times ξ) (hz : t ≠ 0)
    {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    {S : Module.End ℝ E} (hS : ∀ i, S (b i) = g.K ξ (e i) t) :
    ∀ x, g.form ξ t (g.U ξ t) (S x) = t⁻¹ * g.form ξ t (g.U ξ t) x := by
  have he (i : Fin 4) :
      g.form ξ t (g.U ξ t) (S (b i)) = t⁻¹ * g.form ξ t (g.U ξ t) (b i) := by
    rw [hS,hb]
    exact g.tangential ht hz _
  intro x
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma shape_bound (hv : g.RicciFlat) (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1)
    {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    {S : Module.End ℝ E} (hS : ∀ i, S (b i) = g.K ξ (e i) t) :
    (LinearMap.trace ℝ E S)^2 ≤ 4 * LinearMap.trace ℝ E (S * S) := by
  have h4 : Module.finrank ℝ E = 4 := by rw [Module.finrank_eq_card_basis b]; simp
  have hu := g.opt_times ho (Ioo_subset_Icc_self ht)
  exact timelike_trace g.G (p := g.geo ξ t) h4 (g.velocity_neg ho hu) S t⁻¹
    (g.shape_row hu ht.1.ne' hb hS) (g.shape_symm hv hu hb hS)

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
