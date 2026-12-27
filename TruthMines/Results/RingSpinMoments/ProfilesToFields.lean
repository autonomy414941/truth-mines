module

public import TruthMines.Results.RingSpinMoments.Radii
import Mathlib.Tactic.Ring

/-! Represent the diagonal profiles by real smooth functions on the
inverted chart. Derivatives apply in the physical Cartesian frame. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def composed (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : FieldFn :=
  realField (f ∘ diffRadius) (hf.comp diff_smooth)

lemma pd_composed (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : Point) :
    pd u (composed f hf) =
      composed (deriv f) (contDiff_infty_iff_deriv.mp hf).2 * pd u halfDiff := by
  apply value_ext
  intro p
  have hd := (diff_smooth.differentiable (by simp) p).hasFDerivAt
  have hc := (hf.differentiable (by simp) (diffRadius p)).hasDerivAt.comp_hasFDerivAt p hd
  change fderiv ℝ (Complex.ofRealCLM ∘ f ∘ diffRadius) p u =
    ((deriv f (diffRadius p) : ℝ) : ℂ) * fderiv ℝ (Complex.ofRealCLM ∘ diffRadius) p u
  rw [(Complex.ofRealCLM.hasFDerivAt.comp p hc).fderiv,
    (Complex.ofRealCLM.hasFDerivAt.comp p hd).fderiv]
  exact Complex.ofReal_mul _ _

lemma d_composed (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v : Moving) :
    dOp v (composed f hf) =
      composed (deriv f) (contDiff_infty_iff_deriv.mp hf).2 * dOp v halfDiff := by
  simp only [dOp_apply,directional,cart,euler,pd_composed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (z : FieldFn) :
      (∑ j, coord j * (z * pd (basis j) halfDiff)) = z * euler halfDiff := by
    rw [euler,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum, he]
  unfold euler
  ring

variable {r : RingData} (q : Profiles r)

def fieldU := composed (fun s => q.u s-1) (q.u_smooth.sub contDiff_const)
def fieldD := composed q.d q.d_smooth
def fieldB := composed q.b q.b_smooth

def fieldX := fieldU q + halfSum*fieldD q + halfSum^2*fieldB q
def fieldY := fieldU q - halfSum*fieldD q + halfSum^2*fieldB q

lemma field_gap : fieldX q - t*fieldD q = fieldY q := by
  rw [fieldX,fieldY,half_radius]
  ring

@[simp] lemma pack_U : pack (fieldU q) = along (U q) := rfl
@[simp] lemma pack_D : pack (fieldD q) = along (D q) := rfl
@[simp] lemma pack_B : pack (fieldB q) = along (B q) := rfl
@[simp] lemma pack_half : pack halfSum = place X := place_X.symm
@[simp] lemma pack_diff : pack halfDiff = along signed := rfl

@[simp] lemma pack_X : pack (fieldX q) = place (x q) := by
  simp [fieldX,x]
  ring
@[simp] lemma pack_Y : pack (fieldY q) = place (y q) := by
  simp [fieldY,y]
  ring

lemma field_init : value 0 (fieldX q) = -1 := by
  have hu : value 0 (fieldU q) = -1 := by
    change ((q.u (diffRadius 0)-1 : ℝ) : ℂ) = _
    simp [q.root]
  have hs : value 0 halfSum = 0 := by
    change (sumRadius 0 : ℂ) = _
    simp
  simp [fieldX,hu,hs]

lemma field_start : value 0 (fieldD q) ≠ 0 := by
  change (q.d (diffRadius 0) : ℂ) ≠ 0
  simp [q.start,gProfile,g_neg_one,g0_ne,c_ne]

end Chart

end TruthMines.Results.RingSpinMoments
