module

public import TruthMines.Results.VacuumApparentHorizonPenrose.AxisymmetricVacuumODE

/-!
# Scalar graph equation for the future expansion

The equation uses the divergence-form operator ((1-u²) f')'. No inverse power of
1-u² occurs, so the same identity applies at both poles. The exterior comparison
only needs monotonicity on the collar up to ρ = -2/5. Outside it we use round spheres.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


def axTilt (ρ u v : ℝ) : ℝ := (1 - u ^ 2) * v ^ 2 / axR ρ ^ 2

def axGraphTrace (ρ u v : ℝ) : ℝ :=
  let z := axTilt ρ u v
  let s0 := axS ρ * axD ρ
  let c0 := (axQ0 ρ + s0) / 2
  let d0 := (axQ0 ρ - s0) / 2
  let c2 := (axD ρ - s0) / 2
  (z * (axA0 (axD ρ) (axQ0 ρ) (axB ρ) (axS ρ) +
    axA2 (axB ρ) (axS ρ) * axD ρ * u ^ 2) -
    2 * (1 - u ^ 2) * u * v * axB ρ * axD ρ / axR ρ + (c0 + c2 * u ^ 2)) / (1 + z) +
  (d0 + (c0 + c2 - d0) * u ^ 2)

def axGraphRhs (ρ u v : ℝ) : ℝ :=
  let z := axTilt ρ u v
  (2 + 3 * z) * axRp ρ * axR ρ + u * v * z +
    axR ρ ^ 2 * Real.sqrt (1 + z) ^ 3 * axGraphTrace ρ u v

def sphereOp (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) * deriv (deriv f) u - 2 * u * deriv f u

def axMetric : Sym2Field3 := axisymmetricG3 axCScale axR
def axTensor : Sym2Field3 := axisymmetricK3 axCScale axR axD axQ0 axB axS
def axLevel (f : ℝ → ℝ) : Vec3 → ℝ := axisymmetricDefiningFn axCScale axR f
def axCoord (x : Vec3) : ℝ := isoRhoOfRadius axCScale axR ‖x‖

lemma axTilt_nonneg {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (ρ v : ℝ) :
    0 ≤ axTilt ρ u v :=
  div_nonneg (mul_nonneg (by nlinarith [hu.1,hu.2]) (sq_nonneg _)) (sq_nonneg _)

lemma ax_trace_formula (hc : AxisymmetricCoreBounds) {f : ℝ → ℝ}
    {x : Vec3} (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f (polarCos3 x)) :
    surfaceTrace3 axMetric axTensor (axLevel f) x =
      axGraphTrace (axCoord x) (polarCos3 x) (deriv f (polarCos3 x)) :=
  surfaceTrace3_axisymmetricDefiningFn axCScale_pos (ax_admissible hc)
    axD axQ0 axB axS hx (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma expansion_factor {r w : ℝ} (hr : 0 < r) (hw : 0 < w)
    (p z u v a t : ℝ) :
    (r ^ 2 * w ^ 3) * (((2 + 3 * z) * p / r +
      (u * v * (2 + z) - (1 - u ^ 2) * a) / r ^ 2) / w ^ 3 + t) =
    (2 + 3 * z) * p * r + u * v * z + r ^ 2 * w ^ 3 * t -
      ((1 - u ^ 2) * a - 2 * u * v) := by
  field_simp
  ring

lemma ax_expansion_test (hc : AxisymmetricCoreBounds) {f : ℝ → ℝ}
    {x : Vec3} (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f (polarCos3 x)) :
    let u := polarCos3 x
    let e := futureOuterExpansion3 axMetric axTensor (axLevel f) x
    let G := axGraphRhs (axCoord x) u (deriv f u)
    (e = 0 ↔ G = sphereOp f u) ∧ (0 < e ↔ sphereOp f u < G) := by
  let ρ := axCoord x
  let u := polarCos3 x
  let z := axTilt ρ u (deriv f u)
  let w := Real.sqrt (1 + z)
  have hr := (ax_admissible hc).pos ρ
  have hz : 0 ≤ z := axTilt_nonneg (polarCos3_mem_Icc hx) _ _
  have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 < axR ρ ^ 2 * w ^ 3 := by positivity
  have hid : axR ρ ^ 2 * w ^ 3 * futureOuterExpansion3 axMetric axTensor (axLevel f) x =
      axGraphRhs ρ u (deriv f u) - sphereOp f u := by
    unfold futureOuterExpansion3
    rw [ax_trace_formula hc hx hf]
    unfold axMetric axLevel
    rw [meanCurvature3_axisymmetricDefiningFn axCScale_pos (ax_admissible hc)
      (ax_satisfiesVacuumODE hc).deriv_r hx hf]
    exact expansion_factor hr hw (axRp ρ) z u (deriv f u) (deriv (deriv f) u)
      (axGraphTrace ρ u (deriv f u))
  change (_ = 0 ↔ axGraphRhs ρ u (deriv f u) = sphereOp f u) ∧
    (_ ↔ sphereOp f u < axGraphRhs ρ u (deriv f u))
  constructor
  · constructor
    · intro he
      rw [he, mul_zero] at hid
      exact sub_eq_zero.mp hid.symm
    · intro he
      rw [he, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hpos.ne'
  · constructor
    · intro he
      exact sub_pos.mp (hid ▸ mul_pos hpos he)
    · intro he
      have hp := sub_pos.mpr he
      rw [← hid] at hp
      exact pos_of_mul_pos_right hp hpos.le

end TruthMines.VacuumApparentHorizonPenrose
