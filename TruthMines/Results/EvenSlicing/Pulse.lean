module

public import TruthMines.Results.EvenSlicing.Moment

/-!
# Signed spherical averages with controlled support and total variation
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

open Finset

instance orth_countable : SecondCountableTopology (Orth d) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  exact (IsInducing.subtypeVal (t := (Matrix.orthogonalGroup (Fin d) ℝ :
    Set (Matrix (Fin d) (Fin d) ℝ)))).secondCountableTopology

abbrev Test (d : ℕ) := C(Space d, ℝ)
abbrev Operator (d : ℕ) := Test d →ₗ[ℝ] Test d

def vanishes (f : Space d → ℝ) (B : ℝ) : Prop := ∀ x, B < ‖x‖ → f x = 0

def offset (x : Space d) (f : Test d) : Test d :=
  ⟨fun y => f (x+y), by fun_prop⟩

@[simp] lemma offset_apply (x : Space d) (f : Test d) (y : Space d) :
    offset x f y = f (x+y) := rfl

variable [NeZero d]

def ray (s : ℝ) (g : Orth d) := √s • turn g (e0 d)

lemma ray_norm {s : ℝ} (g : Orth d) : ‖ray s g‖ = √s := by
  rw [ray, norm_smul, (turn g).norm_map, norm_e0, mul_one, Real.norm_of_nonneg (sqrt_nonneg _)]

@[fun_prop] lemma ray_cont {A : Type*} [TopologicalSpace A] {g : A → Orth d}
    {s : A → ℝ} (hs : Continuous s) (hg : Continuous g) :
    Continuous (fun x => ray (s x) (g x)) :=
  hs.sqrt.smul (turn_cont hg continuous_const)

def pulse (d : ℕ) [NeZero d] (s : ℝ) : Operator d where
  toFun f := ⟨fun x => ∫ g, f (x+ray s g) ∂orthHaar d, by
    apply average_cont
    unfold Function.uncurry
    fun_prop⟩
  map_add' f k := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    exact integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))
  map_smul' c f := by
    ext x
    simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _

lemma pulse_apply (s : ℝ) (f : Test d) (x : Space d) :
    pulse d s f x = ∫ g, f (x + ray s g) ∂orthHaar d := rfl

lemma pulse_comm (s t : ℝ) (f : Test d) : pulse d s (pulse d t f) = pulse d t (pulse d s f) := by
  ext x
  simp only [pulse_apply]
  rw [integral_integral_swap (compact_int (by unfold Function.uncurry; fun_prop))]
  simp only [add_right_comm x (ray s _)]

def step (j : ℕ) (r : ℝ) := r^2 / j

lemma step_nn (j : ℕ) (r : ℝ) : 0 ≤ step j r := by unfold step; positivity

lemma step_eq {j : ℕ} (hj : 0 < j) (r : ℝ) : j * step j r = r^2 := by
  have : (j:ℝ) ≠ 0 := by positivity
  rw [step, mul_div_cancel₀ _ this]

lemma ray_bound {j i : ℕ} (hj : 0 < j) (hi : i ∈ range (j+1))
    {r : ℝ} (hr : 0 ≤ r) (g : Orth d) : ‖ray (i * step j r) g‖ ≤ r := by
  have h : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [ray_norm]
  exact (sqrt_le_iff.mpr ⟨hr, (mul_le_mul_of_nonneg_right h (step_nn j r)).trans_eq (step_eq hj r)⟩)

/-- The unnormalized difference uses equally spaced *squared* radii. -/
def stencil (d : ℕ) [NeZero d] (j : ℕ) (r : ℝ) : Operator d :=
  ∑ i ∈ range (j+1), signBin j i • pulse d (i * step j r)

lemma stencil_apply (j : ℕ) (r : ℝ) (f : Test d) (x : Space d) :
    stencil d j r f x = ∑ i ∈ range (j+1), signBin j i * pulse d (i * step j r) f x := by
  simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]

lemma stencil_one {j : ℕ} (hj : 0 < j) (r : ℝ) :
    stencil d j r 1 = 0 := by
  ext x
  simp [stencil_apply, pulse_apply, signBin_zero hj]

lemma stencil_comm (j : ℕ) (r s : ℝ) (f : Test d) :
    stencil d j r (stencil d j s f) = stencil d j s (stencil d j r f) := by
  simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [pulse_comm, smul_comm]

lemma stencil_bound {j : ℕ} (hj : 0 < j) {r : ℝ} (hr : 0 ≤ r)
    (f : Test d) (x : Space d) {b : ℝ}
    (h : ∀ z : Space d, ‖z‖ ≤ r → |f (x+z)| ≤ b) :
    |stencil d j r f x| ≤ 2^j * b := by
  rw [stencil_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← signBin_mass, Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [pulse_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := b) ?_).trans_eq (by simp)
  exact ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact h _ (ray_bound hj hi hr g)

lemma stencil_vanishes {j : ℕ} (hj : 0 < j) {r : ℝ} (hr : 0 ≤ r)
    {f : Test d} {B : ℝ} (hf : vanishes f B) :
    vanishes (stencil d j r f) (B+r) := by
  intro x hx
  have h := stencil_bound hj hr f x (b := 0) fun z hz => by
    rw [hf (x+z) (by linarith [norm_sub_le (x+z) z, show ‖x+z-z‖ = ‖x‖ by simp]),
      abs_zero]
  rwa [mul_zero, abs_nonpos_iff] at h

end TruthMines.EvenSlicing
