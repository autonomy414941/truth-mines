module

public import TruthMines.Results.KillingScreenRigidity.Flux
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Removing the apparent singularity of the frame correction -/

def correction (h d A E Q u B x L : ℝ) :=
  h / |d| * (Q - u * B / h^2 - E * (x - L * B / h^2) / (|d| * h + A))

theorem corrected_twist {σ d A E Q u B x X L c w h : ℝ} (hh : 0 < h)
    (hA : 0 < A) (hd : d ≠ 0) (hσ : σ * |d| = d)
    (ha : A = h^2 * c - L * u)
    (he : d^2 * h^2 = A^2 + (L^2 - h^2 * X) * E)
    (ht : d * w = A * x + (L^2 - h^2 * X) * Q - (L * c - u * X) * B) :
    σ * w = h * x - L * B / h +
      (L^2 / h - h * X) * correction h d A E Q u B x L := by
  have hp := abs_pos.mpr hd
  have hn : 0 < |d| * h + A := by positivity
  have hm : (|d| * h - A) * (|d| * h + A) = (L^2 - h^2 * X) * E := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, sq_abs, he]
    ring
  have hc : L * c - u * X = A * L / h^2 + (L^2 - h^2 * X) * u / h^2 := by
    rw [ha]
    field_simp
    ring
  have ht' : |d| * (σ * w) =
      A * (x - L * B / h^2) + (L^2 - h^2 * X) * (Q - u * B / h^2) := by
    rw [mul_left_comm, ← mul_assoc, hσ, ht, hc]
    ring
  have hs : (L^2 - h^2 * X) * (E * (x - L * B / h^2) / (|d| * h + A)) =
      (|d| * h - A) * (x - L * B / h^2) := by
    rw [← mul_div_assoc, ← mul_assoc, ← hm]
    field_simp
  apply mul_left_cancel₀ hp.ne'
  rw [ht', correction]
  have ht'' : (L ^ 2 / h - h * X) * (h / |d|) = (L^2 - h^2 * X) / |d| := by
    field_simp
  rw [← mul_assoc (L^2 / h - h * X), ht'', mul_add |d|, ← mul_assoc |d| (_ / |d|),
    mul_div_cancel₀ _ hp.ne', mul_sub (L^2 - h^2 * X) (Q - _), hs]
  field_simp
  ring

theorem flux_identity {q : Plane} {L h X : Field} {B Q σ w : ℝ}
    (hl : ContDiffAt ℝ ∞ L q) (hh : ContDiffAt ℝ ∞ h q) (hx : ContDiffAt ℝ ∞ X q)
    (hp : 0 < h q)
    (hb : B = along ex L q + L q / q.1)
    (ht : σ * w = h q * along ex X q - L q * B / h q + (L q ^ 2 / h q - h q * X q) * Q) :
    along ex (flux L h X) q =
      -σ * w + (Q + along ex h q / h q) * flux L h X q +
        (Q / 2 - along ex h q / h q - 1 / q.1) * transport L h q := by
  have h₂ : 2 * h q ≠ 0 := (mul_pos two_pos hp).ne'
  have hd := (((has_x hl).pow 2).div ((has_x hh).const_mul 2) h₂).sub
    ((has_x hh).mul (has_x hx))
  rw [(has_x (smooth_flux hl hh hx hp)).unique hd, neg_mul, ht, hb, flux, transport]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv _ q.1]
  field_simp
  ring

end TruthMines.Results.KillingScreenRigidity
end
