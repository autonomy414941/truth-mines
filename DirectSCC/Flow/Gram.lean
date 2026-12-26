module

public import DirectSCC.Flow.Frame
public import DirectSCC.Flow.Expansion
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex

/-! # Gram and mixed pairings in a fixed family of Jacobi fields -/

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

local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

def gram (e : Module.Basis (Fin 4) ℝ E) (ξ : TM) (s : ℝ) : Mat :=
  Matrix.of fun i j => g.form ξ s (g.J ξ (e i) s) (g.J ξ (e j) s)

def cross (e : Module.Basis (Fin 4) ℝ E) (ξ : TM) (s : ℝ) : Mat :=
  Matrix.of fun i j => g.form ξ s (g.J ξ (e i) s) (g.K ξ (e j) s)

lemma gram_unit (e : Module.Basis (Fin 4) ℝ E) (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    IsUnit (g.gram e ξ t).det := by
  obtain ⟨b,hb⟩ := g.frame_exists e ho ht
  have he : g.gram e ξ t = ChartMetricGram.gram g.G.toPseudoRiemannianMetric (g.geo ξ t) b := by
    ext i j
    change _ = g.form ξ t (b i) (b j)
    rw [hb,hb]
    rfl
  rw [he,← Matrix.isUnit_iff_isUnit_det]
  exact ChartMetricGram.gram_unit _ _ _

lemma gram_rate (e : Module.Basis (Fin 4) ℝ E) (hv : g.RicciFlat) (ht : t ∈ g.times ξ) :
    EntryRate (g.gram e ξ) (g.cross e ξ t + g.cross e ξ t) t := by
  intro i j
  have hr := g.rate_JJ ht (e i) (e j)
  rw [g.form_symm ξ t (g.K ξ (e i) t),g.wronskian hv ht (e j)] at hr
  exact hr

lemma gram_mul {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    (A : Module.End ℝ E) (i j : Fin 4) :
    (g.gram e ξ t * LinearMap.toMatrix b b A) i j = g.form ξ t (b i) (A (b j)) := by
  have he (k : Fin 4) : g.gram e ξ t i k = g.form ξ t (b i) (b k) := by
    rw [hb,hb]
    rfl
  conv_rhs => rhs; rw [← b.sum_repr (A (b j))]
  simp only [Matrix.mul_apply,LinearMap.toMatrix_apply,he,map_sum,map_smul,smul_eq_mul,mul_comm]

lemma cross_eq {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    {S : Module.End ℝ E} (hS : ∀ i, S (b i) = g.K ξ (e i) t) :
    g.cross e ξ t = g.gram e ξ t * LinearMap.toMatrix b b S := by
  ext i j
  rw [g.gram_mul hb,hS,hb]
  rfl

lemma cross_rate (hv : g.RicciFlat) (ht : t ∈ g.times ξ)
    {b : Module.Basis (Fin 4) ℝ E} (hb : ∀ i, b i = g.J ξ (e i) t)
    {S : Module.End ℝ E} (hS : ∀ i, S (b i) = g.K ξ (e i) t) :
    EntryRate (g.cross e ξ)
      (g.gram e ξ t * (LinearMap.toMatrix b b S * LinearMap.toMatrix b b S -
        LinearMap.toMatrix b b (g.tidal ξ t))) t := by
  intro i j
  rw [←LinearMap.toMatrix_mul, ←map_sub,g.gram_mul hb,
    LinearMap.sub_apply,Module.End.mul_apply,map_sub]
  have he : g.form ξ t (b i) (S (S (b j))) = g.form ξ t (S (b i)) (S (b j)) :=
    (g.shape_symm hv ht hb hS _ _).trans (g.form_symm _ _ _ _)
  rw [he,hS,hS,hb,hb]
  exact g.rate_JK ht (e i) (e j)

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
