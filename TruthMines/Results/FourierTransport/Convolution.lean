module

public import TruthMines.Results.FourierTransport.Bump

/-!
# Commuting smooth averages at arbitrary radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.WeakSlicing

variable {d : ℕ}

def once (d : ℕ) (h : ℝ) : Operator d where
  toFun f := ⟨fun x => ∫ z, f (x - h • z.val) ∂noise d,
    average_cont (by unfold Function.uncurry; fun_prop)⟩
  map_add' f g := by
    ext x
    exact integral_add
      (compact_int (μ := noise d) (f := fun z => f (x - h • z.val)) (by fun_prop))
      (compact_int (μ := noise d) (f := fun z => g (x - h • z.val)) (by fun_prop))
  map_smul' c f := by
    ext x
    exact integral_const_mul c (fun z : Disk d => f (x - h • z.val))

lemma once_apply (h : ℝ) (f : Test d) (x : Space d) :
    once d h f x = ∫ z, f (x - h • z.val) ∂noise d := rfl

lemma once_one (d : ℕ) (h : ℝ) : once d h 1 = 1 := by
  ext x
  simp [once_apply]

lemma once_comm (h k : ℝ) (f : Test d) :
    once d h (once d k f) = once d k (once d h f) := by
  ext x
  simp only [once_apply]
  rw [integral_integral_swap (μ := noise d) (ν := noise d)
    (f := fun a b => f (x - h • a.val - k • b.val))
    (compact_int (by unfold Function.uncurry; fun_prop))]
  simp only [sub_right_comm x]

def twice (d : ℕ) (r : ℝ) := (once d (r/2)).comp (once d (r/2))

lemma twice_apply (r : ℝ) (f : Test d) (x : Space d) :
    twice d r f x = ∫ z, ∫ w,
      f (x - (r/2) • z.val - (r/2) • w.val) ∂noise d ∂noise d := rfl

lemma twice_one (d : ℕ) (r : ℝ) : twice d r 1 = 1 := by simp [twice,once_one]

lemma twice_comm (r s : ℝ) (f : Test d) :
    twice d r (twice d s f) = twice d s (twice d r f) := by
  simp only [twice,LinearMap.comp_apply,once_comm (r/2) (s/2)]

lemma twice_mono {r : ℝ} (hr : 0 < r) {f g : Test d} {x : Space d}
    (h : ∀ z, ‖z‖ ≤ r → f (x+z) ≤ g (x+z)) : twice d r f x ≤ twice d r g x := by
  have he (z : Disk d) : ‖(r/2) • z.val‖ ≤ r/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp z.property)
  rw [twice,LinearMap.comp_apply,LinearMap.comp_apply,once_apply,once_apply]
  apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
  intro z
  dsimp only
  rw [once_apply,once_apply]
  apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
  intro w
  dsimp only
  rw [sub_sub,sub_eq_add_neg]
  exact h _ (by rw [norm_neg]; linarith [norm_add_le ((r/2) • z.val) ((r/2) • w.val),he z,he w])

def averaging (d : ℕ) : Convolver d where
  smooth := twice d
  smooth_one := fun {r} _ => twice_one d r
  smooth_comm := fun {r s} _ _ {f} _ _ => twice_comm r s f
  smooth_mono := twice_mono
  smooth_mem := by
    intro r hr f x a b h
    have hl := twice_mono hr (f := a • (1:Test d)) (g := f) (x := x)
      fun z hz => by simpa using (h z hz).1
    have hu := twice_mono hr (f := f) (g := b • (1:Test d)) (x := x)
      fun z hz => by simpa using (h z hz).2
    simpa [twice_one] using And.intro hl hu
  translate := by
    intro r hr f x
    simp only [twice_apply,offset_apply, ← add_sub_assoc,add_zero]

end TruthMines.FourierTransport
