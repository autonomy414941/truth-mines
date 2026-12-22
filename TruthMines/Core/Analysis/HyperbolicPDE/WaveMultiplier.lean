module

public import TruthMines.Core.Analysis.HyperbolicPDE.WaveEnergy
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Ring

/-!
# Local multipliers for a spatial divergence-form wave

Testing the variational equation with a moving weight times the actual velocity gives
the signed flux across the level sets. This is the input for finite propagation.
-/

@[expose] public section
open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE
noncomputable section
variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (G : WaveCoefficients I (M := S)) [MeasurableSpace S] (μ : Measure S)

/-- C¹ in each variable, with a jointly continuous weight and time derivative. -/
structure MultiplierRegularityOn (T : Set ℝ) (χ χ' : ℝ → S → ℝ) : Prop where
  time : ∀ t ∈ T, ∀ x, HasDerivAt (fun s => χ s x) (χ' t x) t
  space : ∀ t ∈ T, ContMDiff I 𝓘(ℝ, ℝ) 1 (χ t)
  joint : ContinuousOn (Function.uncurry χ) (T ×ˢ univ)
  jointRate : ContinuousOn (Function.uncurry χ') (T ×ˢ univ)

/-- Interior work, motion of the weight, and flux across its moving level sets. -/
def multiplierPower (u v f χ χ' : ℝ → S → ℝ) (r : ℝ) (x : S) : ℝ :=
  χ r x * powerDensity G u v f r x + χ' r x * energyDensity G u v r x -
    v r x * G.form r x (spatialD I (u r) x) (spatialD I (χ r) x)

/-- The exact localized work–energy identity from testing the equation with the weight times
the velocity. Integrability of the whole right-hand side is part of the conclusion. -/
theorem multiplier_balance [CompactSpace S] [BorelSpace S] [IsFiniteMeasure μ]
    {T : Set ℝ} (hT : IsOpen T) {u v b f χ χ' : ℝ → S → ℝ}
    (hr : WaveRegularityOn G T u v b) (hw : IsWeakWaveOn G μ T u v b f)
    (hc : MultiplierRegularityOn (I := I) T χ χ') {t : ℝ} (ht : t ∈ T) :
    Integrable (multiplierPower G u v f χ χ' t) μ ∧
    HasDerivAt (fun r => ∫ x, χ r x * energyDensity G u v r x ∂μ)
      (∫ x, multiplierPower G u v f χ χ' t x ∂μ) t := by
  let R := fun r x => χ' r x * energyDensity G u v r x + χ r x * rawRate G u v b r x
  let P := multiplierPower G u v f χ χ'
  have hR : ContinuousOn (Function.uncurry R) (T ×ˢ univ) :=
    (hc.jointRate.mul hr.energy_cont).add (hc.joint.mul hr.raw_cont)
  have hd : HasDerivAt (fun r => ∫ x, χ r x * energyDensity G u v r x ∂μ)
      (∫ x, R t x ∂μ) t := by
    apply hasDerivAt_compact_spatial_integral μ hT ht
      (F := fun r x => χ r x * energyDensity G u v r x) (D := R) (hc.joint.mul hr.energy_cont) hR
    intro r h x
    exact (hc.time r h x).mul (hasDerivAt_energyDensity G hr h x)
  let φ := fun x => χ t x * v t x
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ := (hc.space t ht).mul (hr.velocity_space t ht)
  have htest := hw t ht φ hφ (HasCompactSupport.of_compactSpace _)
  let J := fun x => (G.mass t x * b t x + massRate G t x * v t x) * φ x +
    G.form t x (spatialD I (u t) x) (spatialD I φ x) - f t x * φ x
  have hJ : Integrable J μ := (htest.1.add htest.2.1).sub htest.2.2.1
  have hjz : (∫ x, J x ∂μ) = 0 := htest.2.2.2
  have hsplit (x : S) : R t x - P t x = J x := by
    have c1 := ((hc.space t ht).mdifferentiable (by simp) x).hasMFDerivAt
    have v1 := ((hr.velocity_space t ht).mdifferentiable (by simp) x).hasMFDerivAt
    have dφ : spatialD I φ x = χ t x • spatialD I (v t) x + v t x • spatialD I (χ t) x :=
      (c1.mul v1).mfderiv
    dsimp only [R, P, J, multiplierPower, rawRate, powerDensity]
    rw [dφ]
    simp only [φ, map_add, map_smul, smul_eq_mul]
    ring
  have iR := (continuous_spatial_slice hR ht).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have iP : Integrable (P t) μ := by
    apply (iR.sub hJ).congr
    exact Eventually.of_forall fun x => by change R t x - J x = P t x; rw [← hsplit x]; ring
  have hi : (∫ x, R t x - P t x ∂μ) = 0 := (integral_congr_ae (Eventually.of_forall hsplit)).trans hjz
  rw [integral_sub iR iP] at hi
  exact ⟨iP, hd.congr_deriv (sub_eq_zero.mp hi)⟩

end

section
variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (G : WaveCoefficients I (M := S))

omit [IsManifold I ∞ S] in
/-- The diagonal quadratic form of a positive principal cometric is nonnegative, including
at zero. Used for both characteristic flux and conversion of zero energy to zero data. -/
theorem WaveCoefficients.form_nonneg (t : ℝ) (x : S) (p : SliceCovector I x) :
    0 ≤ G.form t x p p := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (G.pos t x p hp).le

omit [IsManifold I ∞ S] in
/-- Sharp normal-flux estimate from positivity of the cometric, including zero speed. -/
theorem flux_cone_bound (t : ℝ) (x : S) (v c : ℝ) (p q : SliceCovector I x)
    (hc : 0 ≤ c) (hq : G.form t x q q ≤ c ^ 2 * G.mass t x) :
    |v * G.form t x p q| ≤ c * ((G.mass t x * v ^ 2 + G.form t x p p) / 2) := by
  rcases hc.eq_or_lt with h | h
  · have qz : q = 0 := by
      by_contra hn
      have hp := G.pos t x q hn
      rw [← h] at hq
      simpa using hp.not_ge (by simpa using hq)
    simp [qz, ← h]
  · have hminus := G.form_nonneg t x (c • p - v • q)
    have hplus := G.form_nonneg t x (c • p + v • q)
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      G.symm t x q p] at hminus hplus
    have hqv := mul_le_mul_of_nonneg_left hq (sq_nonneg v)
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_of_pos_left h).mp <;> nlinarith

end
end TruthMines.Core.Analysis.HyperbolicPDE
