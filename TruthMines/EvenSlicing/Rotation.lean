module

public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rotation averages and the coordinates of a slice
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma average_cont {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → A → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ a, f x a ∂μ := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

lemma compact_int {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

abbrev turn (g : Orth d) := orthToLinearIsometryEquiv g⁻¹
abbrev back (g : Orth d) := orthToLinearIsometryEquiv g

lemma turn_back (g : Orth d) (x : Space d) : turn g (back g x) = x :=
  orthApply_inv_apply _ _

lemma back_turn (g : Orth d) (x : Space d) : back g (turn g x) = x :=
  orthApply_apply_inv _ _

@[fun_prop]
lemma turn_cont {A : Type*} [TopologicalSpace A] {g : A → Orth d} {u : A → Space d}
    (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun x => turn (g x) (u x)) :=
  continuous_orthApply.comp (hg.inv.prodMk hu)

@[fun_prop]
lemma back_cont {A : Type*} [TopologicalSpace A] {g : A → Orth d} {u : A → Space d}
    (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun x => back (g x) (u x)) :=
  continuous_orthApply.comp (hg.prodMk hu)

lemma random_unit (f : Space d → ℝ) {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ g, f (turn g u) ∂orthHaar d) = ∫ g, f (turn g v) ∂orthHaar d := by
  obtain ⟨k, hk⟩ := exists_orth_apply_eq hu hv
  rw [← integral_mul_left_eq_self (μ := orthHaar d) (fun g => f (turn g v)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [turn, orthToLinearIsometryEquiv_apply, mul_inv_rev, orthApply_mul,
    ← hk, orthApply_inv_apply]

lemma keep_norm (V : Submodule ℝ (Space d)) (u : Space d) :
    ‖Vᗮ.starProjection u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (Vᗮ.starProjection.le_of_opNorm_le Vᗮ.starProjection_norm_le u)

lemma keep_dist (V : Submodule ℝ (Space d)) (u v : Space d) :
    dist (Vᗮ.starProjection u) (Vᗮ.starProjection v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact keep_norm V _

lemma split_norm (V : Submodule ℝ (Space d)) (u : Space d) (z : V) :
    ‖(z : Space d) + Vᗮ.starProjection u‖^2 = ‖Vᗮ.starProjection u‖^2 + ‖z‖^2 := by
  have he : Vᗮ.starProjection u ∈ Vᗮ := (Vᗮ.orthogonalProjectionOnto u).property
  rw [norm_add_sq_real, (V.mem_orthogonal _).mp he z z.property, mul_zero, add_zero,
    add_comm]
  rfl

/-- Rotate to fixed coordinates and discard the components in the fiber space. -/
def project (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :=
  Vᗮ.starProjection (back g x)

lemma project_bound (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :
    ‖project V g x‖ ≤ ‖x‖ :=
  (keep_norm V _).trans_eq ((back g).norm_map _)

section
variable [NeZero d]

def orbit (f : Space d → ℝ) (s : ℝ) :=
  ∫ g, f (√s • turn g (e0 d)) ∂orthHaar d

lemma orbit_cont {f : Space d → ℝ} (hf : Continuous f) : Continuous (orbit f) := by
  apply average_cont
  unfold Function.uncurry
  exact hf.comp ((continuous_fst.sqrt).smul (turn_cont continuous_snd continuous_const))

lemma spin (f : Space d → ℝ) (u : Space d) :
    (∫ g, f (turn g u) ∂orthHaar d) = orbit f (‖u‖^2) := by
  simp only [orbit, sqrt_sq (norm_nonneg u)]
  by_cases hu : u = 0
  · simp [hu]
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖u‖⁻¹ • u from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he := random_unit (fun x => f (‖u‖ • x)) hw (norm_e0 d)
  simpa only [← map_smul, w, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)] using he

end

end TruthMines.EvenSlicing
