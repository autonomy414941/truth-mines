module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The elastic collision map

Two particles of equal mass with velocities `v` and `w` collide with apse direction `ω`, a unit
vector. Conservation of momentum and energy forces the velocities after the collision to be

`v' = v - ⟨v - w, ω⟩ ω`,  `w' = w + ⟨v - w, ω⟩ ω`.

For fixed `ω` the map `(v, w) ↦ (v', w')` is a linear involution of the space of velocity pairs, so
it preserves Lebesgue measure. This is the microscopic reversibility behind Boltzmann's H-theorem.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Chapter II.
* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Chapter 3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The velocity pair after an elastic collision of `(v, w)` with apse direction `ω`. -/
def collide (ω : E) (p : E × E) : E × E :=
  (p.1 - ⟪p.1 - p.2, ω⟫ • ω, p.2 + ⟪p.1 - p.2, ω⟫ • ω)

@[simp] theorem collide_fst (ω : E) (p : E × E) :
    (collide ω p).1 = p.1 - ⟪p.1 - p.2, ω⟫ • ω := rfl

@[simp] theorem collide_snd (ω : E) (p : E × E) :
    (collide ω p).2 = p.2 + ⟪p.1 - p.2, ω⟫ • ω := rfl

/-- Momentum is conserved. -/
theorem collide_fst_add_snd (ω : E) (p : E × E) :
    (collide ω p).1 + (collide ω p).2 = p.1 + p.2 := by
  simp only [collide_fst, collide_snd]
  abel

/-- The relative velocity is reflected in the hyperplane orthogonal to `ω`. -/
theorem collide_fst_sub_snd (ω : E) (p : E × E) :
    (collide ω p).1 - (collide ω p).2 = (p.1 - p.2) - (2 * ⟪p.1 - p.2, ω⟫) • ω := by
  simp only [collide_fst, collide_snd, two_mul, add_smul]
  abel

/-- The normal component of the relative velocity changes sign. -/
theorem inner_collide_sub {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    ⟪(collide ω p).1 - (collide ω p).2, ω⟫ = -⟪p.1 - p.2, ω⟫ := by
  rw [collide_fst_sub_snd, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
  ring

/-- Kinetic energy is conserved. -/
theorem norm_sq_collide {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    ‖(collide ω p).1‖ ^ 2 + ‖(collide ω p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [collide_fst, collide_snd]
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, hω, real_inner_smul_right,
    real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs, inner_sub_left]
  ring

/-- The relative speed is conserved. -/
theorem norm_collide_sub {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    ‖(collide ω p).1 - (collide ω p).2‖ = ‖p.1 - p.2‖ := by
  have h : ‖(collide ω p).1 - (collide ω p).2‖ ^ 2 = ‖p.1 - p.2‖ ^ 2 := by
    rw [collide_fst_sub_snd, norm_sub_sq_real, norm_smul, hω, real_inner_smul_right, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Colliding twice with the same apse direction restores the velocities. -/
theorem collide_collide {ω : E} (hω : ‖ω‖ = 1) (p : E × E) : collide ω (collide ω p) = p := by
  have h := inner_collide_sub hω p
  refine Prod.ext ?_ ?_
  · rw [collide_fst ω (collide ω p), h, collide_fst]
    simp
  · rw [collide_snd ω (collide ω p), h, collide_snd]
    simp

/-- Exchanging the two particles commutes with the collision. -/
theorem collide_swap (ω : E) (p : E × E) : collide ω p.swap = (collide ω p).swap := by
  have h : ⟪p.2 - p.1, ω⟫ = -⟪p.1 - p.2, ω⟫ := by rw [← neg_sub, inner_neg_left]
  refine Prod.ext ?_ ?_
  · simp [h]
  · change p.1 + ⟪p.2 - p.1, ω⟫ • ω = p.1 - ⟪p.1 - p.2, ω⟫ • ω
    rw [h, neg_smul]
    exact (sub_eq_add_neg _ _).symm

/-- The collision map as a linear map of the space of velocity pairs. -/
def collideLinear (ω : E) : E × E →ₗ[ℝ] E × E where
  toFun := collide ω
  map_add' p q := by
    have h : ⟪(p + q).1 - (p + q).2, ω⟫ = ⟪p.1 - p.2, ω⟫ + ⟪q.1 - q.2, ω⟫ := by
      rw [← inner_add_left]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      abel
    refine Prod.ext ?_ ?_
    · rw [collide_fst, h, add_smul]
      simp only [Prod.fst_add, collide_fst]
      abel
    · rw [collide_snd, h, add_smul]
      simp only [Prod.snd_add, collide_snd]
      abel
  map_smul' c p := by
    have h : ⟪(c • p).1 - (c • p).2, ω⟫ = c * ⟪p.1 - p.2, ω⟫ := by
      rw [← real_inner_smul_left, smul_sub]
      rfl
    refine Prod.ext ?_ ?_
    · rw [collide_fst, h, mul_smul]
      simp only [Prod.smul_fst, RingHom.id_apply, collide_fst, smul_sub]
    · rw [collide_snd, h, mul_smul]
      simp only [Prod.smul_snd, RingHom.id_apply, collide_snd, smul_add]

@[simp] theorem collideLinear_apply (ω : E) (p : E × E) : collideLinear ω p = collide ω p := rfl

/-- The collision map is jointly continuous in the direction and the velocities. -/
theorem continuous_collide : Continuous fun q : (E × E) × E => collide q.2 q.1 := by
  unfold collide
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An elastic collision preserves Lebesgue measure on the space of velocity pairs. -/
theorem measurePreserving_collide {ω : E} (hω : ‖ω‖ = 1) :
    MeasurePreserving (collide ω) (volume : Measure (E × E)) volume := by
  have hcomp : collideLinear ω ∘ₗ collideLinear ω = LinearMap.id :=
    LinearMap.ext fun p => collide_collide hω p
  have hsq : LinearMap.det (collideLinear ω) * LinearMap.det (collideLinear ω) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hne : LinearMap.det (collideLinear ω) ≠ 0 := left_ne_zero_of_mul_eq_one hsq
  have habs : |(LinearMap.det (collideLinear ω))⁻¹| = 1 := by
    rw [abs_inv, inv_eq_one]
    have h := congrArg abs hsq
    rw [abs_mul, abs_one] at h
    nlinarith [abs_nonneg (LinearMap.det (collideLinear ω))]
  refine ⟨(LinearMap.continuous_of_finiteDimensional (collideLinear ω)).measurable, ?_⟩
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E × E)) hne
  rw [habs, ENNReal.ofReal_one, one_smul] at h
  exact h

/-! ### The space of collisions -/

/-- The space of collisions: a pair of velocities and an apse direction on the unit sphere. -/
abbrev Collision (E : Type*) [NormedAddCommGroup E] : Type _ := (E × E) × sphere (0 : E) 1

/-- Lebesgue measure in both velocities times the surface measure of the unit sphere. -/
def collisionMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Collision E) :=
  (volume : Measure (E × E)).prod (volume : Measure E).toSphere

instance : SFinite (collisionMeasure E) := by
  unfold collisionMeasure
  infer_instance

/-- The collision map on the space of collisions; the apse direction is kept. -/
def scatter (x : Collision E) : Collision E := (collide x.2 x.1, x.2)

/-- Exchange of the two colliding particles. -/
def exchange (x : Collision E) : Collision E := (x.1.swap, x.2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_apse (x : Collision E) : ‖(x.2 : E)‖ = 1 := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem scatter_scatter (x : Collision E) : scatter (scatter x) = x :=
  Prod.ext (collide_collide (norm_apse x) x.1) rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem exchange_exchange (x : Collision E) : exchange (exchange x) = x := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scatter_exchange (x : Collision E) : scatter (exchange x) = exchange (scatter x) :=
  Prod.ext (collide_swap (x.2 : E) x.1) rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normal component of the relative velocity is at most the relative speed. -/
theorem abs_inner_apse_le (x : Collision E) :
    |⟪x.1.1 - x.1.2, (x.2 : E)⟫| ≤ ‖x.1.1 - x.1.2‖ := by
  simpa using abs_real_inner_le_norm (x.1.1 - x.1.2) (x.2 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outgoing speeds are controlled by the incoming ones. -/
theorem one_add_norm_scatter_le (x : Collision E) :
    1 + ‖(scatter x).1.1‖ ≤ (1 + ‖x.1.1‖) * (1 + ‖x.1.2‖) := by
  have h := norm_sq_collide (norm_apse x) x.1
  change 1 + ‖(collide (x.2 : E) x.1).1‖ ≤ _
  have h1 : ‖(collide (x.2 : E) x.1).1‖ ≤ ‖x.1.1‖ + ‖x.1.2‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg ‖(collide (x.2 : E) x.1).2‖,
      mul_nonneg (norm_nonneg x.1.1) (norm_nonneg x.1.2)]
  nlinarith [mul_nonneg (norm_nonneg x.1.1) (norm_nonneg x.1.2)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_scatter : Continuous (scatter (E := E)) :=
  (continuous_collide.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
    continuous_snd

/-- Microscopic reversibility: collisions preserve the measure on the space of collisions. -/
theorem measurePreserving_scatter :
    MeasurePreserving scatter (collisionMeasure E) (collisionMeasure E) := by
  have hswap : MeasurePreserving Prod.swap (collisionMeasure E)
      ((volume : Measure E).toSphere.prod (volume : Measure (E × E))) := Measure.measurePreserving_swap
  have hskew : MeasurePreserving
      (fun q : sphere (0 : E) 1 × (E × E) => (q.1, collide (q.1 : E) q.2))
      ((volume : Measure E).toSphere.prod (volume : Measure (E × E)))
      ((volume : Measure E).toSphere.prod (volume : Measure (E × E))) := by
    refine (MeasurePreserving.id (volume : Measure E).toSphere).skew_product
      (g := fun ω p => collide (ω : E) p) ?_ (ae_of_all _ fun ω => ?_)
    · exact (continuous_collide.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).measurable
    · exact (measurePreserving_collide (by simp)).map_eq
  exact ((Measure.measurePreserving_swap (μ := (volume : Measure E).toSphere)
    (ν := (volume : Measure (E × E)))).comp hskew).comp hswap

/-- Exchanging the particles preserves the measure on the space of collisions. -/
theorem measurePreserving_exchange :
    MeasurePreserving exchange (collisionMeasure E) (collisionMeasure E) :=
  (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))).prod
    (MeasurePreserving.id _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_exchange : Measurable (exchange (E := E)) :=
  (measurable_swap.comp measurable_fst).prodMk measurable_snd

/-- The scattering map as a measurable equivalence. -/
def scatterEquiv : Collision E ≃ᵐ Collision E :=
  MeasurableEquiv.ofInvolutive scatter scatter_scatter continuous_scatter.measurable

/-- The exchange map as a measurable equivalence. -/
def exchangeEquiv : Collision E ≃ᵐ Collision E :=
  MeasurableEquiv.ofInvolutive exchange exchange_exchange measurable_exchange

/-- A property of almost every collision holds, for almost every apse direction, for almost every
velocity pair. -/
theorem ae_apse_of_ae_collision {P : Collision E → Prop} (h : ∀ᵐ x ∂collisionMeasure E, P x) :
    ∀ᵐ ω ∂(volume : Measure E).toSphere, ∀ᵐ p : E × E, P (p, ω) := by
  have hswap : MeasurePreserving Prod.swap
      ((volume : Measure E).toSphere.prod (volume : Measure (E × E))) (collisionMeasure E) :=
    Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae h)

end TruthMines.Core.Analysis.FluidKinetic
