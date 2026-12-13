module

public import TruthMines.SphericalSlicing.Arc

/-!
# Great-circle projections and spherical sliced distance

An ordered orthonormal pair identifies its plane with the complex
numbers. We project onto that plane and normalize to retain the full
oriented direction. The convention at zero is irrelevant almost surely.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

def raw (p : E × E) (x : E) : ℂ := (⟪x,p.1⟫ : ℂ) + (⟪x,p.2⟫ : ℂ) * Complex.I

@[simp] lemma raw_re (p : E × E) (x : E) : (raw p x).re = ⟪x,p.1⟫ := by simp [raw]

@[simp] lemma raw_im (p : E × E) (x : E) : (raw p x).im = ⟪x,p.2⟫ := by simp [raw]

local notation "S" => sphere (0 : E) 1

def slice (p : E × E) (x : S) : ℂ := η (raw p x)

lemma slice_bound (p : E × E) (x : S) : ‖slice p x‖ ≤ 1 := normalize_le _

lemma slice_range (p : E × E) (x : S) : slice p x = 0 ∨ ‖slice p x‖ = 1 := by
  by_cases hx : raw p x = 0
  · left; simp [slice, hx]
  · right; exact NormedSpace.norm_normalize hx

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma slice_joint : Measurable (Function.uncurry (slice (E := E))) := by
  have h : Measurable (fun z : (E × E) × (S) => raw z.1 z.2) := by unfold raw; fun_prop
  exact h.norm.inv.smul h

omit [FiniteDimensional ℝ E] in
lemma measurable_slice (p : E × E) : Measurable (slice p) := by
  have h : Measurable (fun x : S => raw p x) := by unfold raw; fun_prop
  exact h.norm.inv.smul h

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma slice_unit : ∀ᵐ p ∂law E, ∀ᵐ x ∂μ, ‖slice p x‖ = 1 := by
  apply (Measure.ae_ae_comm (by exact measurableSet_eq_fun (slice_joint (E := E)).norm measurable_const)).mpr
  refine ae_of_all _ fun x => ?_
  rw [law]
  apply (ae_map_iff (measurable_gram (E := E)).aemeasurable (by
    exact measurableSet_eq_fun ((slice_joint (E := E)).comp (measurable_id.prodMk
      (measurable_const (a := x)))).norm measurable_const)).mpr
  have he : (x:E) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := γ)).ae
    (ReciprocalIsotropy.ae_inner_ne he)] with p hp
  apply NormedSpace.norm_normalize
  intro h
  apply hp
  have hh := congrArg Complex.re h
  rw [raw_re] at hh
  change ⟪(x:E),p.1⟫ = 0
  rw [← NormedSpace.norm_smul_normalize p.1, real_inner_smul_right]
  exact mul_eq_zero_of_right _ hh

def sliceDist (p : E × E) := transport μ ν (slice p)

lemma measurable_sliceDist : Measurable (sliceDist μ ν) :=
  measurable_transport μ ν slice_joint slice_bound

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma sliceDist_bound (p : E × E) : sliceDist μ ν p ≤ 2 :=
  transport_bound μ ν (slice_bound _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma sliceDist_nonneg (p : E × E) : 0 ≤ sliceDist μ ν p :=
  transport_nonneg μ ν (slice_bound _)

lemma integrable_sliceDist : Integrable (sliceDist μ ν) (law E) :=
  int_bounded (measurable_sliceDist μ ν) (K := 2) fun p => by
    rw [abs_of_nonneg (sliceDist_nonneg μ ν _)]
    exact sliceDist_bound _ _ _

/-- Spherical sliced one-Wasserstein distance with chord cost on each circle. -/
def sliced := ∫ p, sliceDist μ ν p ∂law E

lemma sliced_nonneg : 0 ≤ sliced μ ν := integral_nonneg (sliceDist_nonneg μ ν)

end TruthMines.SphericalSlicing
