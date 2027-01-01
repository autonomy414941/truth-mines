module

public import TruthMines.Results.WeakSlicing.Thickening

/-!
# Commuting local averages for odd codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open scoped InnerProductSpace

namespace Slab

variable {d n : ℕ} (A : Slab d n)

def law (r : ℝ) : Measure (Band r) :=
  if hr : 0 < r then
    (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank hr).choose
  else Measure.dirac ⟨0,le_rfl,sq_nonneg _⟩

instance law_prob (r : ℝ) : IsProbabilityMeasure (A.law r) := by
  unfold law
  split
  · exact (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank ‹0 < r›).choose_spec.1
  · infer_instance

abbrev Draw (d : ℕ) (r : ℝ) := Band r × Orth d

def samples (r : ℝ) : Measure (Draw d r) := (A.law r).prod (orthHaar d)

instance samples_prob (r : ℝ) : IsProbabilityMeasure (A.samples r) := by
  unfold samples
  infer_instance

variable [NeZero d]

def jump {r : ℝ} (a : Draw d r) := ray a.1.val a.2

@[fun_prop] lemma jump_cont {X : Type*} [TopologicalSpace X] {r : ℝ} {a : X → Draw d r}
    (ha : Continuous a) : Continuous (fun x => jump (a x)) := by
  unfold jump
  fun_prop

lemma jump_le {r : ℝ} (hr : 0 < r) (a : Draw d r) : ‖jump a‖ ≤ r := by
  rw [jump, ray_norm]
  exact sqrt_le_iff.mpr ⟨(hr).le,a.1.property.2⟩

def smooth (r : ℝ) : Operator d where
  toFun f := ⟨fun x => ∫ a, f (x + jump a) ∂A.samples r,
    average_cont (by unfold Function.uncurry; fun_prop)⟩
  map_add' f g := by
    ext x
    exact integral_add
      (compact_int (f := fun a => f (x + jump a)) (by fun_prop) (μ := A.samples r))
      (compact_int (f := fun a => g (x + jump a)) (by fun_prop) (μ := A.samples r))
  map_smul' c f := by
    ext x
    exact integral_const_mul c (fun a => f (x + jump a))

lemma smooth_apply (r : ℝ) (f : Test d) (x : Space d) :
    A.smooth r f x = ∫ a, f (x + jump a) ∂A.samples r := rfl

lemma smooth_one (r : ℝ) : A.smooth r 1 = 1 := by
  ext x
  simp [smooth_apply]

lemma smooth_comm (r k : ℝ) (f : Test d) :
    A.smooth r (A.smooth k f) = A.smooth k (A.smooth r f) := by
  ext x
  simp only [smooth_apply]
  rw [integral_integral_swap (μ := A.samples r) (ν := A.samples k)
    (f := fun a b => f (x+jump a+jump b)) (compact_int (by unfold Function.uncurry; fun_prop))]
  simp only [add_right_comm x]

lemma smooth_mono {r : ℝ} (hr : 0 < r) {f g : Test d} {x : Space d}
    (h : ∀ z, ‖z‖ ≤ r → f (x+z) ≤ g (x+z)) : A.smooth r f x ≤ A.smooth r g x := by
  rw [smooth_apply, smooth_apply]
  exact integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    fun a => h _ (jump_le hr _)

lemma smooth_mem {r : ℝ} (hr : 0 < r) {f : Test d} {x : Space d} {a b : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → f (x+z) ∈ Icc a b) :
    A.smooth r f x ∈ Icc a b := by
  have he (y : Space d) (hy : ‖y‖ ≤ r) := h y hy
  have hl := A.smooth_mono hr (f := a • (1:Test d)) (g := f) (x := x)
    fun z hz => by simpa using (he z hz).1
  have hu := A.smooth_mono hr (f := f) (g := b • (1:Test d)) (x := x)
    fun z hz => by simpa using (he z hz).2
  simpa only [map_smul,smooth_one,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one,mem_Icc] using And.intro hl hu

lemma smooth_vanishes {r : ℝ} (hr : 0 < r) {f : Test d} {B : ℝ} (hf : vanishes f B) :
    vanishes (A.smooth r f) (B + r) := by
  intro x hx
  suffices A.smooth r f x ∈ Icc (0:ℝ) 0 by simpa using this
  apply A.smooth_mem hr
  intro z hz
  have e := norm_sub_le (x+z) z
  rw [add_sub_cancel_right] at e
  simp [hf _ (by linarith : B < ‖x+z‖)]

def averages : Averages d where
  smooth := A.smooth
  smooth_one := fun {r} _ => A.smooth_one r
  smooth_mem := A.smooth_mem
  smooth_mono := A.smooth_mono
  smooth_comm := fun {r s} _ _ {f} _ _ => A.smooth_comm r s f

lemma offset_zero {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) (x : Space d) (s : ℝ) (hs : (B+‖x‖)^2 < s) :
    orbit (offset x f) s = 0 := by
  have hray : B + ‖x‖ < √s := (lt_sqrt (by positivity)).mpr hs
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun g => hf _ ?_
  have h := norm_sub_le (x+ray s g) x
  rw [add_sub_cancel_left, ray_norm] at h
  change B < ‖x+ray s g‖
  linarith

lemma smooth_sum (i : ℕ) {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) (x : Space d) :
    radialFactor A.Wide (n+1) (scale i) * A.smooth (scale i) f x =
      radialSum A.Wide (n+1) (scale i) (orbit (offset x f)) := by
  have hi : Integrable (fun a : Draw d (scale i) => f (x+jump a)) (A.samples (scale i)) :=
    compact_int (by fun_prop)
  have he := (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank (scale_pos i)).choose_spec.2
    (orbit (offset x f)) (orbit_cont (offset x f).continuous) ((B+‖x‖)^2) (offset_zero hB hf x)
  rw [he,smooth_apply,samples,integral_prod _ hi,law,dite_eq_left (scale_pos i)]
  rfl

end Slab

end TruthMines.WeakSlicing
