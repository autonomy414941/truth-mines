module

public import DirectSCC.Flow.Gram
public import DirectSCC.Flow.Bound

/-! # Raychaudhuri comparison including the final cut point -/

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

def θ (e : Module.Basis (Fin 4) ℝ E) (ξ : TM) :=
  expansion (g.gram e ξ) (g.cross e ξ)

def weight (e : Module.Basis (Fin 4) ℝ E) (ξ : TM) (s : ℝ) :=
  Real.sqrt |(g.gram e ξ s).det|

lemma weight_rate (e : Module.Basis (Fin 4) ℝ E) (hv : g.RicciFlat)
    (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (g.weight e ξ) (g.weight e ξ t * g.θ e ξ t) t :=
  volume_rate (g.gram_unit e ho ht) (g.gram_rate e hv (g.opt_times ho (Ioo_subset_Icc_self ht)))

lemma weight_cont (e : Module.Basis (Fin 4) ℝ E) (ht : t ∈ g.times ξ) :
    ContinuousAt (g.weight e ξ) t := by
  have hd := EntryRate.det_diff (G := g.gram e ξ) (t := t)
    (fun i j => (g.rate_JJ ht (e i) (e j)).differentiableAt)
  exact hd.continuousAt.abs.sqrt

/-- Four-dimensional vacuum Raychaudhuri inequality for the full
Jacobi determinant, including the radial factor. -/
lemma theta_rate (e : Module.Basis (Fin 4) ℝ E) (hv : g.RicciFlat)
    (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ a, HasDerivAt (g.θ e ξ) a t ∧ g.θ e ξ t ^ 2 ≤ -4 * a := by
  have hu := g.opt_times ho (Ioo_subset_Icc_self ht)
  obtain ⟨b,hb⟩ := g.frame_exists e ho ht
  let S : Module.End ℝ E := b.constr ℝ (fun i => g.K ξ (e i) t)
  have hS (i : Fin 4) : S (b i) = g.K ξ (e i) t := b.constr_basis ℝ _ _
  have hd := g.gram_unit e ho ht
  have ha := g.cross_eq hb hS
  have h := expansion_rate hd (g.gram_rate e hv hu) ha (g.cross_rate hv hu hb hS)
  rw [←LinearMap.toMatrix_mul,←LinearMap.trace_eq_matrix_trace,
    ←LinearMap.trace_eq_matrix_trace,g.trace_zero hv,sub_zero] at h
  refine ⟨_,h,?_⟩
  unfold θ
  rw [expansion_eq hd ha,←LinearMap.trace_eq_matrix_trace,neg_mul_neg]
  exact g.shape_bound hv ho ht hb hS

lemma weight_bound (e : Module.Basis (Fin 4) ℝ E) (hv : g.RicciFlat)
    (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    g.weight e ξ 1 ≤ g.weight e ξ t / t ^ 4 := by
  have hm := scaled_antitone (θ := g.θ e ξ) (Q := g.weight e ξ)
    (fun _ hs => g.theta_rate e hv ho hs) (fun _ hs => g.weight_rate e hv ho hs)
    (fun _ _ => Real.sqrt_nonneg _)
  have hc : ContinuousAt (fun s => g.weight e ξ s / s ^ 4) (1:ℝ) :=
    (g.weight_cont e ho.one).div (continuousAt_id.pow 4) (by simp)
  have ha : Tendsto (fun s => g.weight e ξ s / s ^ 4) (𝓝[<] (1:ℝ)) (𝓝 (g.weight e ξ 1)) := by
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Iio (1:ℝ))
  apply le_of_tendsto ha
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.2)] with s hs hs'
  exact hm ht ⟨ht.1.trans hs',hs⟩ hs'.le

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
