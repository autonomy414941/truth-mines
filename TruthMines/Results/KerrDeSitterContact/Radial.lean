module

public import TruthMines.Results.KerrDeSitterContact.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

/-- Divided difference at r of U² − R(r) D. -/
private def Q (k : Model) (r z : ℝ) : ℝ :=
  (k.ω^2 + k.R r * k.ℓ) * (z^3 + r*z^2 + r^2*z + r^3) +
  (-2*k.ω*(k.a-k.ω*k.a^2) - k.R r*(1-k.ℓ*k.a^2)) * (z+r) + 2*k.m*k.R r

private theorem factor (hd : k.D r ≠ 0) (z : ℝ) :
    (z-r)*Q k r z = k.U z ^ 2 - k.R r*k.D z := by
  have v : k.R r * k.D r = k.U r ^ 2 := div_mul_cancel₀ _ hd
  unfold D U at v
  unfold Q D U
  linear_combination v

private theorem diagonal (hd : k.D r ≠ 0) : Q k r r = k.D r * deriv k.R r := by
  have hq : DifferentiableAt ℝ (Q k r) r := by unfold Q; fun_prop
  have d := (((hasDerivAt_id' r).sub_const r).mul hq.hasDerivAt)
  have h : (fun z => (z-r)*Q k r z) =ᶠ[𝓝 r] fun z => (k.R z - k.R r) * k.D z := by
    filter_upwards [(diffD k r).continuousAt.eventually_ne hd] with z hz
    rw [factor hd, sub_mul, show k.R z * k.D z = k.U z ^ 2 from div_mul_cancel₀ _ hz]
  have e := (((diffR hd).hasDerivAt.sub_const (k.R r)).mul (diffD k r).hasDerivAt)
  have j := d.unique (e.congr_of_eventuallyEq h)
  simpa only [one_mul, sub_self, zero_mul, add_zero, mul_comm] using j

private theorem aboveChord (h : k.Shell) (hr : r ∈ Ioo k.b k.c) (hp : 0 < k.R r)
    {y z : ℝ} (hy : k.b < y) (hz : y < z) :
    (z-k.b) * Q k r y < (z-y) * Q k r k.b + (y-k.b) * Q k r z := by
  have h0 := h.left
  have h1 := h.radialPos hr
  have h2 := h.cosmological
  have h3 := h0.trans hy
  have h4 := h3.trans hz
  have : 0 < (k.ω^2 + k.R r*k.ℓ) * (y-k.b) * (z-y) * (z-k.b) * (k.b+y+z+r) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith))
      (by linarith)) (by positivity)
  unfold Q
  linear_combination this

/-- At a latitude admitting radial tangency, the second radial derivative
points away from *any* distinct radius with no larger R. -/
theorem Shell.repulsion (h : k.Shell) (hr : r ∈ Ioo k.b k.c) (hp : 0 < k.R r)
    {z : ℝ} (hz : z ∈ Ioo k.b k.c) (he : k.R z ≤ k.R r) :
    (r < z → deriv k.R r < 0) ∧ (z < r → 0 < deriv k.R r) := by
  have hd := h.positive r hr
  have hdz := h.positive z hz
  have left : Q k r k.b ≤ 0 := by
    have l := factor hd.ne' k.b
    rw [h.inner, mul_zero, sub_zero] at l
    by_contra! hq
    exact (mul_neg_of_neg_of_pos (sub_neg.2 hr.1) hq).not_ge (l.symm ▸ sq_nonneg _)
  have right : (z-r) * Q k r z ≤ 0 := by
    rw [factor hd.ne',sub_nonpos]
    exact (div_le_iff₀ hdz).mp he
  constructor
  · intro lt
    have a := aboveChord h hr hp hr.1 lt
    rw [diagonal hd.ne'] at a
    have b : Q k r z ≤ 0 := nonpos_of_mul_nonpos_right right (sub_pos.2 lt)
    by_contra! hq
    exact a.not_ge (le_trans (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 lt.le) left)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr.1.le) b))
      (mul_nonneg (sub_nonneg.2 hz.1.le) (mul_nonneg hd.le hq)))
  · intro lt
    have a := aboveChord h hr hp hz.1 lt
    rw [diagonal hd.ne'] at a
    have b : 0 ≤ Q k r z := by
      by_contra! hq
      exact right.not_gt (mul_pos_of_neg_of_neg (sub_neg.2 lt) hq)
    by_contra! hq
    exact a.not_ge (le_trans (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 lt.le) left)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hz.1.le) (mul_nonpos_of_nonneg_of_nonpos hd.le hq)))
      (mul_nonneg (sub_nonneg.2 hr.1.le) b))

end TruthMines.Results.KerrDeSitterContact.Model
