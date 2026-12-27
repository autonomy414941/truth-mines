module

public import TruthMines.Results.RingSpinMoments.Statement.SpinEnd
public import TruthMines.Results.RingSpinMoments.Bracket
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! Compute the lowered symbols from the real coordinate metric. In particular
the inverse metric is cancelled on a neighborhood where the metric is nonsingular. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma realMatrix_cast (H : SymmetricField) (p : Point) (i j : Axis) :
    (realMatrix H p i j : ℂ) = value p (full H i j) := by
  change ((value p (full H i j)).re : ℂ) = _
  have hr := H.real i j p
  simp only [full,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_mul,value_t,Complex.add_re,Complex.ofReal_add,
    Complex.re_ofReal_mul,Complex.ofReal_mul,hr]
  split <;> simp

lemma realMatrix_diff (H : SymmetricField) (i j : Axis) (p : Point) :
    DifferentiableAt ℝ (fun q => realMatrix H q i j) p :=
  Complex.reCLM.differentiableAt.comp p (val_diff (full H i j) p)

lemma metric_regular (H : SymmetricField) :
    ∀ᶠ p in 𝓝 (0 : Point), (realMatrix H p).det ≠ 0 := by
  have hc : Continuous (realMatrix H) :=
    continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun p =>
      (realMatrix_diff H i j p).continuousAt
  have h0 : realMatrix H 0 = 1 := by
    apply Matrix.ext
    intro i j
    apply Complex.ofReal_injective
    rw [realMatrix_cast]
    simp [full,Matrix.one_apply,value_t,radiusSq,apply_ite]
  apply hc.matrix_det.continuousAt.eventually_ne
  simp [h0]

lemma entry_derivative (H : SymmetricField) (p : Point) (i a b : Axis) :
    (physical i (fun q => realMatrix H q a b) p : ℂ) =
      value p t * value p (act i (H.coeffs a b)) := by
  have h : Complex.ofRealCLM ∘ (fun q => realMatrix H q a b) = (full H a b).val :=
    funext fun q => realMatrix_cast H q a b
  have hd := congrArg (fun f : Point → ℂ => fderiv ℝ f p (frame i p)) h
  change fderiv ℝ (Complex.ofRealCLM ∘ (fun q => realMatrix H q a b)) p (frame i p) =
    value p (pd (frame i p) (full H a b)) at hd
  rw [fderiv_comp p Complex.ofRealCLM.differentiableAt (realMatrix_diff H a b p),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at hd
  unfold physical
  rw [← Complex.ofRealCLM_apply,hd]
  simp only [full,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply,map_add]
  rw [← cart_product]
  split <;> simp

def lowerPart (H : SymmetricField) (i : Axis) : MatFn :=
  Matrix.of fun a b => (1/2 : ℂ) • (act i (H.coeffs b a) + act b (H.coeffs i a) -
    act a (H.coeffs i b))

lemma lowered_eq (H : SymmetricField) {p : Point} (hp : (realMatrix H p).det ≠ 0)
    (i : Axis) : lowered H p i = value p t • atPoint p (lowerPart H i) := by
  apply Matrix.ext
  intro a b
  simp only [lowered, Matrix.of_apply, Coordinate.lower_christoffel physical hp,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_sub, entry_derivative, Matrix.smul_apply,
    atPoint_apply, lowerPart, map_smul,map_add,map_sub, smul_eq_mul]
  ring

end Kelvin

end TruthMines.Results.RingSpinMoments
