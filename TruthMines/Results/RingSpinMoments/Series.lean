module

public import TruthMines.Results.RingSpinMoments.Statement.Kelvin
public import TruthMines.Results.RingSpinMoments.Taylor
import Mathlib.Tactic.Ring

/-! The directional symbol of a smooth field in the inverted chart. -/
@[expose] public noncomputable section
open Filter PowerSeries
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Series := PowerSeries ℂ

lemma smooth_val (f : FieldFn) : ContDiff ℝ ∞ f.val := f.property

@[simp] lemma value_coord (p : Point) (i : Axis) : value p (coord i) = (p i : ℂ) := rfl

lemma value_pd (v : Point) (f : FieldFn) (p : Point) :
    value p (pd v f) = fderiv ℝ f.val p v := rfl

lemma value_ext {f g : FieldFn} (h : ∀ p, value p f = value p g) : f = g :=
  Subtype.ext (funext h)

lemma pd_coord (v : Point) (i : Axis) :
    pd v (coord i) = algebraMap ℂ FieldFn (v i : ℂ) := by
  apply value_ext
  intro p
  rw [value_pd]
  change fderiv ℝ (varCLM i) p v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

def realPart (n : Vec) : Point := fun i => (n i).re
def imagPart (n : Vec) : Point := fun i => (n i).im

def jet (n : Vec) : FieldFn →ₐ[ℂ] Series where
  toFun f := Taylor.jet (realPart n) (imagPart n) f.val
  map_zero' := Taylor.jet_zero _ _
  map_one' := (Taylor.jet_const (realPart n) (imagPart n) 1).trans (map_one _)
  map_mul' f g := Taylor.jet_mul _ _ (smooth_val f).contDiffAt (smooth_val g).contDiffAt
  map_add' f g := Taylor.jet_add _ _ (smooth_val f).contDiffAt (smooth_val g).contDiffAt
  commutes' c := Taylor.jet_const _ _ c

def dir (n : Vec) : Derivation ℂ FieldFn FieldFn :=
  pd (realPart n) + Complex.I • pd (imagPart n)

lemma jet_dir (n : Vec) (f : FieldFn) : jet n (dir n f) = derivative (jet n f) :=
  Taylor.jet_diff _ _ f.val

@[simp] lemma constant_jet (n : Vec) (f : FieldFn) :
    constantCoeff (jet n f) = value 0 f :=
  Taylor.jet_zero_coeff _ _ f.val

lemma jet_congr (n : Vec) {f g : FieldFn} (h : ∀ᶠ p in 𝓝 0, value p f = value p g) :
    jet n f = jet n g :=
  Taylor.jet_congr _ _ (f := f.val) (g := g.val) h

lemma dir_coord (n : Vec) (i : Axis) :
    dir n (coord i) = algebraMap ℂ FieldFn (n i) := by
  apply value_ext
  intro p
  change value p (pd (realPart n) (coord i) + Complex.I • pd (imagPart n) (coord i)) = _
  simp only [pd_coord, map_add, map_smul, AlgHom.commutes, smul_eq_mul, realPart, imagPart]
  change (↑(n i).re : ℂ) + Complex.I * ↑(n i).im = n i
  rw [mul_comm, Complex.re_add_im]

lemma jet_coord (n : Vec) (i : Axis) : jet n (coord i) = C (n i) * X := by
  apply derivative.ext
  · rw [← jet_dir, dir_coord, AlgHom.commutes, Derivation.leibniz, derivative_C,
      derivative_X]
    simp
  · simp

lemma decompose (p : Point) : ∑ i, p i • basis i = p := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]

lemma dir_sum (n : Vec) (f : FieldFn) :
    dir n f = ∑ i, n i • pd (basis i) f := by
  apply value_ext
  intro p
  change value p (pd (realPart n) f + Complex.I • pd (imagPart n) f) = _
  simp only [map_add, map_smul, map_sum, value_pd]
  have hv (v : Point) : fderiv ℝ f.val p v = ∑ i, (v i : ℂ) * fderiv ℝ f.val p (basis i) := by
    conv => lhs; rw [← decompose v]
    simp only [map_sum, map_smul, Complex.real_smul]
  rw [hv (realPart n), hv (imagPart n), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [realPart, imagPart, smul_eq_mul, ← mul_assoc, ← add_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

end Kelvin

end TruthMines.Results.RingSpinMoments
