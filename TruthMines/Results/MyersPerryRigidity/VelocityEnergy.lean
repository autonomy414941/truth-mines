module
public import TruthMines.Results.MyersPerryRigidity.RadialZone
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the velocity far out by the two Killing first integrals. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Far
open Ref

variable {a b : ℝ} {x : E}

/-- The time-space cross terms cancel in this combination. -/
def energy (M : Matrix I I ℝ) (u : E) :=
  form M u u - 2 * u 0 * form M u (e 0)

theorem norm_sq (v : Vec5) : ‖v‖^2 = ∑ i, (coords v i)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [coords,Real.norm_eq_abs]

theorem polar (hx : 0 < r x) (u : E) :
    ∑ i, (u i)^2 = (u 0)^2 + (n x ⬝ᵥ u)^2 +
      r x ^ 2 * (((dn x 1 ⬝ᵥ u)^2 + (dn x 2 ⬝ᵥ u)^2) +
        ((dn x 3 ⬝ᵥ u)^2 + (dn x 4 ⬝ᵥ u)^2)) := by
  have he : n x ⬝ᵥ u = n x 1 * u 1 + n x 2 * u 2 + n x 3 * u 3 + n x 4 * u 4 := by
    rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_four,n_time,zero_mul,zero_add]
    rfl
  rw [Fin.sum_univ_succ,Fin.sum_univ_four]
  change (u 0)^2 + ((u 1)^2 + (u 2)^2 + (u 3)^2 + (u 4)^2) = _
  simp only [dn_apply,div_pow,← add_div,mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]
  linear_combination -(n x ⬝ᵥ u)^2 * unit hx - 2 * (n x ⬝ᵥ u) * he

theorem plane_bound {s R : ℝ} (h : 12*s^2 ≤ R^2) (p q t d f : ℝ) :
    3/4 * ((p^2+q^2)*t^2 + R^2*(d^2+f^2)) ≤
    (p^2+q^2)*t^2 - 2*t*s*(p*f-q*d) + (R^2+s^2)*(d^2+f^2) := by
  linarith only [sq_nonneg (p*t - 4*s*f),sq_nonneg (q*t + 4*s*d),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d^2+f^2 by positivity)]

theorem energy_eq (a b : ℝ) (x u : E) :
    energy (reference a b x) u =
    (1-mass a b / omega a b x) * (u 0)^2 + (n x ⬝ᵥ u)^2 -
      2 * (n x ⬝ᵥ u) * (spin a b x ⬝ᵥ u) +
      (r x ^ 2 + a^2) * ((dn x 1 ⬝ᵥ u)^2 + (dn x 2 ⬝ᵥ u)^2) +
      (r x ^ 2 + b^2) * ((dn x 3 ⬝ᵥ u)^2 + (dn x 4 ⬝ᵥ u)^2) +
      mass a b / omega a b x * (n x ⬝ᵥ u - spin a b x ⬝ᵥ u)^2 := by
  have he : n x ⬝ᵥ e 0 = 0 := by simp [e]
  have hd (i : I) (hi : i ≠ 0) : dn x i ⬝ᵥ e 0 = 0 := by
    rw [dn_apply,he]; simp [e,hi]
  have hv : dv x ⬝ᵥ e 0 = 1 := by rw [dv_apply,he]; simp [e]
  rw [energy,Ref.evaluate,Ref.evaluate,hv,he,spin_apply a b x (e 0),hd 1 (by decide),
    hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),dv_apply]
  ring

theorem scale_large (a b : ℝ) : 1 + a^2 + b^2 ≤ mass a b := by
  unfold mass
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]

theorem lower (hr : 4 * mass a b ≤ r x) (u : E) :
    3/4 * (∑ i, (u i)^2) ≤ energy (reference a b x) u := by
  have hm := scale_large a b
  have hp : 1 ≤ mass a b := by nlinarith
  have hx : 0 < r x := by linarith
  have ht : 16 * mass a b ≤ r x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ r x)]
  have hs : mass a b / omega a b x ≤ 1/4 := by
    apply (div_le_iff₀ (omega_pos hx a b)).mpr
    unfold omega
    linarith only [ht,hp,mul_nonneg (sq_nonneg a)
      (add_nonneg (sq_nonneg (n x 3)) (sq_nonneg (n x 4))),
      mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg (n x 1)) (sq_nonneg (n x 2)))]
  have hv := plane_bound (by nlinarith : 12*a^2 ≤ r x ^ 2)
    (n x 1) (n x 2) (n x ⬝ᵥ u) (dn x 1 ⬝ᵥ u) (dn x 2 ⬝ᵥ u)
  have hw := plane_bound (by nlinarith : 12*b^2 ≤ r x ^ 2)
    (n x 3) (n x 4) (n x ⬝ᵥ u) (dn x 3 ⬝ᵥ u) (dn x 4 ⬝ᵥ u)
  rw [polar hx,energy_eq]
  have hq := mul_nonneg (div_nonneg (zero_le_one.trans hp) (omega_pos hx a b).le)
    (sq_nonneg (n x ⬝ᵥ u - spin a b x ⬝ᵥ u))
  apply le_add_of_le_of_nonneg _ hq
  rw [spin_apply]
  linarith only [hv,hw,mul_le_mul_of_nonneg_right hs (sq_nonneg (u 0)),
    congrArg (fun t => t * (n x ⬝ᵥ u)^2) (unit hx)]

end Far

end TruthMines.Results.MyersPerryRigidity
