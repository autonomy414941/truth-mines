module

public import TruthMines.Core.Analysis.HyperbolicPDE.VariationalCauchy
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Actual time-path graph and adjoint of the nonautonomous wave test form

The time spaces are real Bochner L²; the compact-slab continuous profiles are bounded
by ordinary compactness. The last theorem identifies the Hilbert adjoint test pairing
with the two actual integrals for every element of the closed time-trajectory graph.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- All C¹ energy-valued time paths vanishing at the selected endpoint; the derivative is
an explicit second component so both Sobolev traces and duality can use one linear space. -/
def zeroPaths (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : ℝ) :
    Submodule ℝ ((ℝ → V) × (ℝ → V)) where
  carrier := {q | Continuous q.2 ∧ (∀ r, HasDerivAt q.1 (q.2 r) r) ∧ q.1 b = 0}
  zero_mem' := ⟨continuous_const, fun r => by simp, rfl⟩
  add_mem' := by
    rintro x y ⟨hx,dx,zx⟩ ⟨hy,dy,zy⟩
    exact ⟨hx.add hy, fun r => HasDerivAt.add (dx r) (dy r), by simpa using congrArg₂ (· + ·) zx zy⟩
  smul_mem' := by
    rintro c x ⟨hx,dx,zx⟩
    refine ⟨continuous_const.smul hx, fun r => (dx r).const_smul c, ?_⟩
    change c • x.1 b = 0
    rw [zx, smul_zero]

theorem zeroPaths_continuous {b : ℝ} (q : zeroPaths V b) : Continuous q.val.1 :=
  continuous_iff_continuousAt.2 (fun x => (q.property.2.1 x).continuousAt)

theorem zeroPaths_contDiff {b : ℝ} (q : zeroPaths V b) : ContDiff ℝ 1 q.val.1 := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (q.property.2.1 r).differentiableAt, ?_⟩
  have h : deriv q.val.1 = q.val.2 := funext (fun r => (q.property.2.1 r).deriv)
  rw [h]
  exact q.property.1

def pathOfContDiff {b : ℝ} (φ : ℝ → V) (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) :
    zeroPaths V b :=
  ⟨(φ, deriv φ), (contDiff_one_iff_deriv.mp hφ).2,
    fun x => ((contDiff_one_iff_deriv.mp hφ).1 x).hasDerivAt, hb⟩

omit [InnerProductSpace ℝ V] in
theorem memLp_slab {s t : ℝ} {v : ℝ → V} (hv : Continuous v) : MemLp v 2 (slab s t) := by
  obtain ⟨r, _, hr⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc : (uIcc s t).Nonempty)
    hv.norm.continuousOn
  apply MemLp.of_bound hv.aestronglyMeasurable ‖v r‖
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact hr (Icc_subset_uIcc (Ioc_subset_Icc_self hx))

abbrev timePhase (V H : Type*) [NormedAddCommGroup V] [NormedAddCommGroup H] (s t : ℝ) :=
  WithLp 2 (TimeL2 V s t × TimeL2 H s t)

def timeLpLinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (s t : ℝ) :
    C(ℝ,V) →ₗ[ℝ] TimeL2 V s t where
  toFun := fun v => (memLp_slab (s := s) (t := t) v.continuous).toLp v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pathValues (s : ℝ) : zeroPaths V s →ₗ[ℝ] C(ℝ,V) where
  toFun := fun q => ⟨q.val.1, zeroPaths_continuous q⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pathVelocities (J : V →L[ℝ] H) (s : ℝ) : zeroPaths V s →ₗ[ℝ] C(ℝ,H) where
  toFun := fun q => ⟨J ∘ q.val.2, J.continuous.comp q.property.1⟩
  map_add' x y := by ext r; exact J.map_add (x.val.2 r) (y.val.2 r)
  map_smul' c x := by ext r; exact J.map_smul c (x.val.2 r)

/-- The actual spatial energy and pivot derivative pair of a smooth path embedded in the
time Hilbert product, without positing any solution or evolution equation. -/
def trialPair (J : V →L[ℝ] H) (s t b : ℝ) : zeroPaths V b →ₗ[ℝ] timePhase V H s t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 V s t) (TimeL2 H s t)).symm.toLinearMap.comp <|
    (((timeLpLinear V s t).comp (pathValues b)).prod
      ((timeLpLinear H s t).comp (pathVelocities J b)))

/-- The Hilbert graph of zero-initial energy paths. Its second field is the genuine pivot
time derivative on smooth paths; to identify it on the closure we pass the endpoint-tested
kinematic identity through continuous linear pairings. -/
def trialGraph (J : V →L[ℝ] H) (s t : ℝ) : Submodule ℝ (timePhase V H s t) :=
  (trialPair J s t s).range.topologicalClosure

instance instTrialComplete [CompleteSpace V] [CompleteSpace H] (J : V →L[ℝ] H) (s t : ℝ) :
    CompleteSpace (trialGraph J s t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Continuous pivot Riesz vector representing a time-dependent coefficient at a
continuous test field. This definition is pointwise in time and contains no PDE data. -/
def dualProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : ℝ → Form E) (ha : Continuous a) : C(ℝ,E) →ₗ[ℝ] C(ℝ,E) where
  toFun f := ⟨fun r => (InnerProductSpace.toDual ℝ E).symm (a r (f r)),
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (ha.clm_apply f.continuous)⟩
  map_add' f g := by
    ext r
    change (InnerProductSpace.toDual ℝ E).symm (a r (f r + g r)) = _
    rw [map_add, map_add]
    rfl
  map_smul' c f := by ext r; simp

/-- The actual two Riesz functions representing the variational wave pairing against a
terminal-zero test path: stiffness on its value, minus mass on its pivot derivative. -/
def ambientAdjoint [CompleteSpace V] [CompleteSpace H] {s t : ℝ} {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) : zeroPaths V t →ₗ[ℝ] timePhase V H s t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 V s t) (TimeL2 H s t)).symm.toLinearMap.comp <|
    (((timeLpLinear V s t).comp ((dualProfile G.stiffness G.stiffness_c1.continuous).comp
      (pathValues t))).prod
      (-((timeLpLinear H s t).comp ((dualProfile G.mass G.mass_c1.continuous).comp
        (pathVelocities J t)))))

/-- The closed trajectory graph fixes the kinematics. The projection is Hilbert
orthogonal projection and does not solve the wave equation. -/
def adjointOnTrial [CompleteSpace V] [CompleteSpace H] {s t : ℝ} {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) : zeroPaths V t →ₗ[ℝ] trialGraph J s t :=
  (trialGraph J s t).orthogonalProjectionOnto.toLinearMap.comp (ambientAdjoint G)

theorem adjointOnTrial_inner [CompleteSpace V] [CompleteSpace H] {s t : ℝ} {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) (x : trialGraph J s t) (φ : zeroPaths V t) :
    inner ℝ x (adjointOnTrial G φ) = inner ℝ (x.val) (ambientAdjoint G φ) :=
  (trialGraph J s t).inner_orthogonalProjectionOnto_eq_of_mem_left x (ambientAdjoint G φ)

theorem timeLpLinear_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s t : ℝ) (g : C(ℝ,E)) :
    (timeLpLinear E s t g : ℝ → E) =ᵐ[slab s t] g :=
  (memLp_slab (s := s) (t := t) g.continuous).coeFn_toLp

theorem coefficient_contract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s t : ℝ} (a : ℝ → Form E) (ha : Continuous a) (φ : C(ℝ,E))
    (q : TimeL2 E s t) :
    Integrable (fun r => a r (φ r) (q r)) (slab s t) ∧
      inner ℝ q (timeLpLinear E s t (dualProfile a ha φ)) =
        ∫ r, a r (φ r) (q r) ∂slab s t := by
  let y := timeLpLinear E s t (dualProfile a ha φ)
  have h : (fun r : ℝ => inner ℝ (q r) (y r)) =ᵐ[slab s t] (fun r => a r (φ r) (q r)) := by
    filter_upwards [timeLpLinear_ae s t (dualProfile a ha φ)] with r hr
    change inner ℝ (q r) ((timeLpLinear E s t (dualProfile a ha φ)) r) = _
    rw [hr, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) q y).congr h, ?_⟩
  exact integral_congr_ae h

/-- The projected adjoint has literally the physical stiffness-work and momentum-work
pairings, and not the norm of an artificially declared operator. -/
theorem adjoint_is_variational_form [CompleteSpace V] [CompleteSpace H] {s t : ℝ}
    {J : V →L[ℝ] H} (G : PrincipalForms J s t) (q : trialGraph J s t) (φ : zeroPaths V t) :
    inner ℝ q (adjointOnTrial G φ) =
      (∫ r, G.stiffness r (φ.val.1 r) ((WithLp.ofLp q.val).1 r) ∂slab s t) -
      (∫ r, G.mass r (J (φ.val.2 r)) ((WithLp.ofLp q.val).2 r) ∂slab s t) := by
  rw [adjointOnTrial_inner, WithLp.prod_inner_apply]
  change inner ℝ (WithLp.ofLp q.val).1
      (timeLpLinear V s t (dualProfile G.stiffness G.stiffness_c1.continuous (pathValues t φ))) +
    inner ℝ (WithLp.ofLp q.val).2
      (-(timeLpLinear H s t (dualProfile G.mass G.mass_c1.continuous (pathVelocities J t φ)))) = _
  rw [inner_neg_right, (coefficient_contract G.stiffness _ _ _).2,
    (coefficient_contract G.mass _ _ _).2]
  rfl

end
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
