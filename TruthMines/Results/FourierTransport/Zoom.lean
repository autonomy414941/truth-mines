module

public import TruthMines.Results.FourierTransport.Estimate
public import TruthMines.Results.FourierTransport.Convolution

/-!
# Rescale a localized test to the unit smoothing radius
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

open scoped Convolution ContDiff

variable {d : ℕ} {r R L H : ℝ} {f : Test d}

def zoom (h : ℝ) (f : Test d) (x : Space d) := f (h • x)

lemma once_zoom (h : ℝ) (f : Test d) (x : Space d) :
    once d h f (h • x) = smooth (bell d) (zoom h f) x := by
  rw [once_apply,noise_integral (fun z => f (h • x - h • z)),smooth,convolution_def]
  simp only [zoom,smul_sub]
  rfl

def view (r : ℝ) (f : Test d) := smooth (bell d) (zoom (r/2) f)

lemma view_eq (r : ℝ) (f : Test d) : zoom (r/2) (once d (r/2) f) = view r f :=
  funext (once_zoom (r/2) f)

lemma view_diff (r : ℝ) (f : Test d) : ContDiff ℝ ∞ (view r f) :=
  smooth_diff _ (by unfold zoom; fun_prop)

lemma view_bound (hf : ∀ x, |f x| ≤ H) (r : ℝ) (x : Space d) : |view r f x| ≤ H := by
  rw [← view_eq, zoom, once_apply]
  refine (abs_integral_le_integral_abs ..).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using!
    (integral_mono (compact_int (by fun_prop)) (integrable_const H)
      (fun z : Disk d => hf ((r/2) • x - (r/2) • z.val)) (μ := noise d))

lemma view_support (hr : 0 < r) (hR : r ≤ R) (hf : vanishes f (5*R)) :
    vanishes (view r f) (11*(R/r)) := by
  have he : vanishes (zoom (r/2) f) (10*(R/r)) := by
    intro x hx
    apply hf
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp at hx
    linarith
  have ha := smooth_support (bell d) he
  intro x hx
  apply ha
  change 10*(R/r) + 1 < ‖x‖
  linarith [(one_le_div hr).mpr hR]

lemma twice_read (μ : Measure (Space d)) (hL : 0 < L) (hr : 0 < r) (f : Test d) :
    read μ L (twice d r f) = ∫ y, smooth (bell d) (view r f) y ∂μ.map ((2/(L*r)) • ·) := by
  have hc := (smooth_diff (bell d) (view_diff r f).continuous).continuous
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [twice,LinearMap.comp_apply]
  rw [← view_eq,← once_zoom,smul_smul,show r/2 * (2/(L*r)) = L⁻¹ by field_simp]

end TruthMines.FourierTransport
