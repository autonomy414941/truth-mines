module

public import DirectSCC.Flow.Area
public import DirectSCC.Flow.Separated

/-! # Timelike measure contraction in dimension four -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}


variable {p : M} {Q : Set M} {a : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
lemma scale_mass (hv : g.RicciFlat) (h : g.GH) (p : M) (hq : IsClosed Q)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (a ^ 4) * g.mass p (g.rays p Q) ≤ g.mass p (g.vectors p Q a) := by
  let L : X →L[ℝ] X := a • ContinuousLinearMap.id ℝ X
  let A := g.rays p Q
  have hd : L.det = a ^ 4 := by
    change LinearMap.det (a • (LinearMap.id : X →ₗ[ℝ] X)) = _
    rw [LinearMap.det_smul,LinearMap.det_id]
    simp
  have hi : InjOn L A := (smul_right_injective X ha.1.ne').injOn
  have hm : MeasurableSet A := measurable_sigma (g.rays_compact h p hq)
  let f := fun v => ENNReal.ofReal (g.density basis4 p v)
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (f := L) (f' := fun _ => L) (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) hi f
  change ENNReal.ofReal (a^4) * (∫⁻ v in A, f v) ≤ ∫⁻ v in L '' A, f v
  rw [he,hd,abs_of_nonneg (show 0 ≤ a^4 by positivity),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hm
  intro v hv'
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (g.density_bound basis4 hv hv'.1 ha)) _

/-- Timelike measure contraction for the full maximal vacuum spacetime.
At time one no injectivity of the endpoint map is required. -/
theorem contraction [SecondCountableTopology M] (hν : g.IsVolume ν)
    (hv : g.RicciFlat) (h : g.GH) (hq : IsClosed Q) (hp : ∀ q ∈ Q, 0 < g.dist p q)
    (ha : a ∈ Ioc (0:ℝ) 1) :
    ENNReal.ofReal (a ^ 4) * ν Q ≤ ν (g.slice p Q a) := by
  rcases ha.2.eq_or_lt with rfl | hlt
  · simp [g.slice_one h hp]
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,hlt⟩
  have ha'' := Ioo_subset_Icc_self ha'
  have hb : ν Q ≤ g.mass p (g.rays p Q) := by
    have he := g.slice_eq h hp
    have hc : MeasurableSet (g.exp p '' g.rays p Q) := he.symm ▸ hq.measurableSet
    exact (congrArg ν he).symm.trans_le (g.area hν (g.rays_domain p Q)
      (measurable_sigma (g.rays_compact h p hq)) hc).1
  refine (mul_le_mul_right hb _).trans ((g.scale_mass hv h p hq ha').trans_eq ?_)
  exact ((g.area hν (g.vectors_domain ha'') (measurable_sigma (g.vectors_compact h p hq a))
    (measurable_sigma (g.slice_compact h p hq ha''))).2 (g.slice_injective p Q ha')).symm

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
