module

public import TruthMines.Results.EvenSlicing.Pulse

/-!
# Translation along the fibers of random projections
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

abbrev Frames (V : Submodule ℝ (Space d)) := Orth d × V

def bundle (V : Submodule ℝ (Space d)) : Measure (Frames V) :=
  (orthHaar d).prod volume

instance (V : Submodule ℝ (Space d)) : SFinite (bundle V) := by
  unfold bundle
  infer_instance

instance (V : Submodule ℝ (Space d)) : IsFiniteMeasureOnCompacts (bundle V) := by
  unfold bundle
  infer_instance

def shift {V : Submodule ℝ (Space d)} (a : Frames V) := turn a.1 (a.2 : Space d)

@[fun_prop] lemma shift_cont {V : Submodule ℝ (Space d)} : Continuous (shift (V := V)) :=
  turn_cont continuous_fst (continuous_subtype_val.comp continuous_snd)

lemma shift_norm {V : Submodule ℝ (Space d)} (a : Frames V) : ‖shift a‖ = ‖a.2‖ :=
  (turn _).norm_map _

def fiber (V : Submodule ℝ (Space d)) (f : Test d) (x : Space d) :=
  ∫ a, f (x + shift a) ∂bundle V

lemma far_zero {f : Test d} {B : ℝ} (hf : vanishes f B) {x u z : Space d}
    {r : ℝ} (hu : ‖u‖ ≤ r) (hz : B + ‖x‖ + r < ‖z‖) : f (x+z+u) = 0 := by
  refine hf _ ?_
  have h := norm_sub_le (x+z+u) (x+u)
  rw [show x+z+u-(x+u) = z by abel] at h
  linarith [norm_add_le x u]

lemma fiber_int (V : Submodule ℝ (Space d)) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x : Space d) : Integrable (fun a => f (x + shift a)) (bundle V) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  refine HasCompactSupport.intro (isCompact_univ.prod
    (isCompact_closedBall (0:V) (B + ‖x‖))) fun a ha => ?_
  simp only [Set.mem_prod, mem_univ, mem_closedBall, dist_zero_right, true_and, not_le] at ha
  have hh := far_zero hf (x := x) (z := shift a) (le_refl ‖(0:Space d)‖)
    (by simpa only [norm_zero, add_zero, shift_norm] using ha)
  simpa only [add_zero] using hh

lemma fiber_double (V : Submodule ℝ (Space d)) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x : Space d) :
    fiber V f x = ∫ g, ∫ z : V, f (x + turn g (z:Space d)) ∂volume ∂orthHaar d :=
  (integral_integral (μ := orthHaar d) (ν := (volume : Measure V))
    (f := fun g z => f (x + turn g (z:Space d))) (fiber_int V hf x)).symm

lemma fiber_sum {ι : Type*} (V : Submodule ℝ (Space d)) (s : Finset ι) (f : ι → Test d)
    {B : ℝ} (hf : ∀ i ∈ s, vanishes (f i) B) (x : Space d) :
    fiber V (∑ i ∈ s, f i) x = ∑ i ∈ s, fiber V (f i) x := by
  simp only [fiber, ContinuousMap.sum_apply]
  exact integral_finsetSum s fun i hi => fiber_int V (hf i hi) x

lemma fiber_sub (V : Submodule ℝ (Space d)) {f g : Test d} {A B : ℝ}
    (hf : vanishes f A) (hg : vanishes g B) (x : Space d) :
    fiber V (f-g) x = fiber V f x - fiber V g x :=
  integral_sub (fiber_int V hf x) (fiber_int V hg x)

lemma fiber_smul (V : Submodule ℝ (Space d)) (c : ℝ) (f : Test d) (x : Space d) :
    fiber V (c • f) x = c * fiber V f x := integral_const_mul _ _

section
variable [NeZero d]

lemma pulse_fiber (V : Submodule ℝ (Space d)) {f k : Test d} {B : ℝ} (hf : vanishes f B)
    (hk : ∀ x, k x = fiber V f x) (s : ℝ) (x : Space d) :
    pulse d s k x = fiber V (pulse d s f) x := by
  have hi : Integrable (Function.uncurry
      (fun a g => f (x+shift a + ray s g))) ((bundle V).prod (orthHaar d)) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
    refine HasCompactSupport.intro ((isCompact_univ.prod
      (isCompact_closedBall (0:V) (B + ‖x‖ + √s))).prod isCompact_univ) fun a ha => ?_
    simp only [Set.mem_prod, mem_univ, mem_closedBall, dist_zero_right, true_and, and_true,
      not_le] at ha
    exact far_zero hf (ray_norm _).le (by rwa [shift_norm])
  simp only [pulse_apply, hk, fiber]
  rw [integral_integral_swap hi]
  simp only [add_right_comm x (ray s _)]

lemma pulse_vanishes {f : Test d} {B r s : ℝ} (hf : vanishes f B) (hs : √s ≤ r) :
    vanishes (pulse d s f) (B+r) := by
  intro x hx
  rw [pulse_apply, integral_eq_zero_of_ae]
  refine ae_of_all _ fun g => hf _ ?_
  have e := norm_sub_le (x+ray s g) (ray s g)
  rw [add_sub_cancel_right, ray_norm] at e
  linarith

lemma stencil_fiber (V : Submodule ℝ (Space d)) {f k : Test d} {B : ℝ} (hf : vanishes f B)
    (hk : ∀ x, k x = fiber V f x) {j : ℕ} (hj : 0 < j) {r : ℝ} (hr : 0 ≤ r)
    (x : Space d) :
    stencil d j r k x = fiber V (stencil d j r f) x := by
  rw [stencil_apply]
  have hi : ∀ i ∈ Finset.range (j+1),
      vanishes (signBin j i • pulse d (i * step j r) f) (B+r) := by
    intro i hi y hy
    have e := ray_bound hj hi hr (1:Orth d)
    rw [ray_norm] at e
    rw [ContinuousMap.smul_apply, pulse_vanishes hf e _ hy, smul_zero]
  simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [fiber_sum V _ _ hi]
  exact Finset.sum_congr rfl fun _ _ => by rw [fiber_smul, pulse_fiber V hf hk]

end

end TruthMines.EvenSlicing
