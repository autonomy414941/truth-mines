module

public import DirectSCC.Flow.Fan

/-! # Jacobian comparison along every timelike maximizing direction -/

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

def differential (p : M) (v : E) : E →L[ℝ] E := mfderiv I₀ I₀ (g.exp p) v

def volumeMatrix (e : Module.Basis (Fin 4) ℝ E) (p : M) (v : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => g.G.form (g.exp p v) (g.differential p v (e i))
    (g.differential p v (e j))

/-- Four-volume density of the maximal exponential in a linear basis. -/
def density (e : Module.Basis (Fin 4) ℝ E) (p : M) (v : E) :=
  Real.sqrt |(g.volumeMatrix e p v).det|

lemma volume_eq (e : Module.Basis (Fin 4) ℝ E) (ht : t ∈ g.times ξ) :
    g.gram e ξ t = (t ^ 2) • g.volumeMatrix e ξ.1 (t • (ξ.2 : E)) := by
  let A : M → Form E := fun q => g.G.form q
  let Y := g.differential ξ.1 (t • (ξ.2 : E))
  ext i j
  change A (g.geo ξ t) (g.leg ξ (e i) t : E) (g.leg ξ (e j) t : E) =
    (t^2) * A (g.exp ξ.1 (t • (ξ.2 : E))) (Y (e i)) (Y (e j))
  rw [g.leg_eq ht,g.leg_eq ht,(g.line ht).2]
  change A (g.geo ξ t) (Y (t • e i)) (Y (t • e j)) = _
  simp only [map_smul,smul_apply,smul_eq_mul,pow_two,mul_assoc]

lemma weight_eq (e : Module.Basis (Fin 4) ℝ E) (ht : t ∈ g.times ξ) :
    g.weight e ξ t = t ^ 4 * g.density e ξ.1 (t • (ξ.2 : E)) := by
  unfold weight density
  rw [g.volume_eq e ht,Matrix.det_smul,Fintype.card_fin,abs_mul,
    abs_of_nonneg (show 0 ≤ (t ^ 2) ^ 4 by positivity),Real.sqrt_mul (by positivity),
    show (t ^ 2) ^ 4 = (t ^ 4) ^ 2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

theorem density_bound (e : Module.Basis (Fin 4) ℝ E) (hv : g.RicciFlat)
    (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    g.density e ξ.1 (ξ.2 : E) ≤ g.density e ξ.1 (t • (ξ.2 : E)) := by
  have h := g.weight_bound e hv ho ht
  rw [g.weight_eq e ho.one,one_pow,one_mul,one_smul,
    g.weight_eq e (g.opt_times ho (Ioo_subset_Icc_self ht)),
    mul_div_cancel_left₀ _ (pow_ne_zero _ ht.1.ne')] at h
  exact h

lemma density_positive (e : Module.Basis (Fin 4) ℝ E)
    (ho : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < g.density e ξ.1 (t • (ξ.2 : E)) := by
  have h : 0 < g.weight e ξ t := Real.sqrt_pos.mpr (abs_pos.mpr (g.gram_unit e ho ht).ne_zero)
  rw [g.weight_eq e (g.opt_times ho (Ioo_subset_Icc_self ht))] at h
  exact pos_of_mul_pos_right h (pow_nonneg ht.1.le _)

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
