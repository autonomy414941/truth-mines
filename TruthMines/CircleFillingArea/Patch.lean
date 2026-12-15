module

public import TruthMines.CircleFillingArea.Stokes
import Mathlib.Tactic.Linarith

/-!
# From metric speeds to a calibration on one patch

A frame `A` represents the metric tensor `Aᵀ A` in the parameter square.
We ask for the metric speeds of the parametrization, so the estimate on
differentials of the distance coordinates follows from the metric itself.
The area element is `|det A|`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TruthMines.CircleFillingArea

def lengthSq (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

def frameDet (A : Plane ≃ₗ[ℝ] Plane) : ℝ :=
  (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1

/-- A parametrized Riemannian square in a metric space. The values of the
Lipschitz extension outside the closed unit square play no role in the area.
Metric derivatives are only prescribed almost everywhere. -/
structure Patch (X : Type*) [PseudoMetricSpace X] where
  map : Plane → X
  bound : ℝ≥0
  lipschitz : LipschitzWith bound map
  frame : Plane → Plane ≃ₗ[ℝ] Plane
  speeds : ∀ᵐ x ∂volume.restrict square, ∀ w : Plane,
    Tendsto (fun t : ℝ ↦ (dist (map (x + t • w)) (map x) / t) ^ 2)
      (𝓝[>] 0) (𝓝 (lengthSq (frame x w)))
  integrable : IntegrableOn (fun x ↦ |frameDet (frame x)|) square

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι]

def Patch.area (P : Patch X) : ℝ := ∫ x in square, |frameDet (P.frame x)|

lemma Patch.area_nonneg (P : Patch X) : 0 ≤ P.area :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Comass in the convention that each label has its own unit disk of gradients. -/
def UnitComass (D : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ u v : ι → ℝ, (∀ i, u i ^ 2 + v i ^ 2 ≤ 1) → |D u v - D v u| ≤ 1

omit [Fintype ι] in
lemma frame_expansion (A : Plane ≃ₗ[ℝ] Plane) (L : Plane →L[ℝ] (ι → ℝ)) (w : Plane) :
    L (A.symm w) = w.1 • L (A.symm (1, 0)) + w.2 • L (A.symm (0, 1)) := by
  have hw : w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) = w := by ext <;> simp
  simpa only [map_add, map_smul] using (congrArg (fun z ↦ L (A.symm z)) hw).symm

omit [Fintype ι] in
lemma frame_disk (A : Plane ≃ₗ[ℝ] Plane) (L : Plane →L[ℝ] (ι → ℝ))
    (hL : ∀ w i, (L w i) ^ 2 ≤ lengthSq (A w)) (i : ι) :
    (L (A.symm (1, 0)) i) ^ 2 + (L (A.symm (0, 1)) i) ^ 2 ≤ 1 := by
  have h := hL (A.symm (L (A.symm (1, 0)) i, L (A.symm (0, 1)) i)) i
  rw [frame_expansion, A.apply_symm_apply] at h
  simp only [lengthSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sq] at h
  nlinarith

/-- The measured directions can have any scale and angle in the parameter plane. -/
theorem UnitComass.bound {D : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} (hD : UnitComass D)
    (A : Plane ≃ₗ[ℝ] Plane) (L : Plane →L[ℝ] (ι → ℝ))
    (hL : ∀ w i, (L w i) ^ 2 ≤ lengthSq (A w)) :
    |jacobian D L| ≤ |frameDet A| := by
  let u := L (A.symm (1, 0))
  let v := L (A.symm (0, 1))
  have formula (w : Plane) : L w = (A w).1 • u + (A w).2 • v := by
    simpa only [A.symm_apply_apply] using frame_expansion A L (A w)
  have heq : jacobian D L = frameDet A * (D u v - D v u) := by
    rw [jacobian, formula, formula (0, 1)]
    simp only [frameDet, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hD u v (frame_disk A L hL))

theorem Patch.differential_bound (P : Patch X) {F : X → ι → ℝ} (hF : LipschitzWith 1 F) :
    ∀ᵐ x ∂volume.restrict square, ∀ w i,
      (fderiv ℝ (F ∘ P.map) x w i) ^ 2 ≤ lengthSq (P.frame x w) := by
  let : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  filter_upwards [P.speeds,
    ae_restrict_of_ae ((hF.comp P.lipschitz).ae_differentiableAt (μ := volume))]
    with x hspeed hx
  intro w i
  have h := (hx.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto ((h.apply_nhds i).pow 2) (hspeed w) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hc := (dist_le_pi_dist (F (P.map (x + t • w))) (F (P.map x)) i).trans
    (hF.dist_le_mul _ _)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hc
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply,
    inv_mul_eq_div]
  exact sq_le_sq.mpr (by rw [abs_div, abs_of_pos ht, abs_of_nonneg
    (div_nonneg dist_nonneg ht.le)]; exact div_le_div_of_nonneg_right hc ht.le)

/-- A form can be defined on all coordinate vectors but only needs its
derivative bound on the profiles actually admitted by the metric constraints. -/
structure Calibration (S : Set (ι → ℝ)) where
  form : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ
  bound : ℝ≥0
  lipschitz : LipschitzOnWith bound form S
  differentiable : ∀ p ∈ S, DifferentiableAt ℝ form p
  comass : ∀ p ∈ S, UnitComass (fderiv ℝ form p)

theorem Patch.calibration (P : Patch X) {F : X → ι → ℝ} (hF : LipschitzWith 1 F)
    {S : Set (ι → ℝ)} (hS : ∀ y, F y ∈ S) (C : Calibration S) :
    ∃ b : ℝ, b ≤ P.area ∧
      Tendsto (Grid.boundaryAction (edge C.form) (F ∘ P.map)) atTop (𝓝 b) := by
  have hf := hF.comp P.lipschitz
  have hα : LipschitzWith (C.bound * (1 * P.bound)) (C.form ∘ F ∘ P.map) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := C.lipschitz.dist_le_mul _ (hS (P.map x)) _ (hS (P.map y))
    rw [NNReal.coe_mul, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) C.bound.coe_nonneg)
  obtain ⟨hint, hlim⟩ := stokes_square hf hα
    (Eventually.of_forall fun x ↦ C.differentiable _ (hS (P.map x)))
  refine ⟨_, ?_, hlim⟩
  apply integral_mono_ae hint P.integrable
  filter_upwards [P.differential_bound hF] with x hx
  exact (le_abs_self _).trans ((C.comass _ (hS (P.map x))).bound (P.frame x) _ hx)

end TruthMines.CircleFillingArea
