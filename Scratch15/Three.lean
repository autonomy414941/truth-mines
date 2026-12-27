module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

/-!
Finite-width calculation with the extra costs still present. The inputs
are the geometric comparison on three vertices, the scalar secant bounds,
and the positive layer step. No assertion of a slope law or an arithmetic
input is built into the conclusions.
-/

noncomputable section
set_option autoImplicit false

namespace Projection.Three
open Filter Topology

/-- The residual t may be chosen *after* both incident profiles. T is
the effective width after rescaling. The actual width b still includes
both charges at y. -/
theorem retained_loss {v v' u w T b t d p y r c : ℝ}
    (hb : 0 < b) (hv : 0 ≤ v) (hT : 0 ≤ T) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hb' : b = y+p+w*r) (ht : T*w = t)
    (hmono : v ≤ v') (hcost : v' - v ≤ w*d)
    (hthree : b*u ≤ v'*((y+p)*T-c)) :
    v*c/b - t*d ≤ T*v-u := by
  have hprod : 0 ≤ v'*(w*r*T) := by
    exact mul_nonneg (hv.trans hmono) (mul_nonneg (mul_nonneg hw hr) hT)
  have hh : b*u ≤ v'*(b*T-c) := by
    rw [hb'] at hthree ⊢
    linarith only [hthree, hprod]
  have hgap := mul_le_mul_of_nonneg_left hcost (mul_nonneg hb.le hT)
  have hc' := mul_le_mul_of_nonneg_right hmono hc
  rw [sub_le_iff_le_add, div_le_iff₀ hb, ← ht]
  linarith only [hh, hgap, hc']

/-- With y the comparison width on the deterministic path, bound the loss
from below on every history still in the tube. -/
theorem ratio_bound {v b y η c m R D : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hc : m - η ≤ c) (hd : b ≤ y + η)
    (hD : v*c/b - D ≤ R) :
    v*m/y - (D + v*η*(y+m)/(b*y)) ≤ R := by
  have h : b*m ≤ c*y + η*(y+m) := by
    linarith only [mul_le_mul_of_nonneg_right hc hy.le, mul_le_mul_of_nonneg_right hd hm]
  apply le_trans _ hD
  have h' := mul_le_mul_of_nonneg_left h hv
  field_simp
  linarith only [h']

/-- A scalar version of the stopped positive comparison. The error can
include a uniform bound times the probability of an early stop. -/
theorem forward {n : ℕ} {M y : ℕ → ℝ} {k r : ℝ}
    (h0 : k * y 0 ≤ M 0) (hy : ∀ i, 0 < y i)
    (hstep : ∀ i, i < n →
      M i * y (i+1) - r * (y i * y (i+1)) ≤ M (i+1) * y i) :
    (k - n*r) * y n ≤ M n := by
  induction n with
  | zero => simpa using h0
  | succ i ih =>
    have hi := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hh := mul_le_mul_of_nonneg_right hi (hy (i+1)).le
    apply le_of_mul_le_mul_right _ (hy i)
    push_cast
    linarith only [hh, hstep i (Nat.lt_succ_self _)]

/-- In the affine one-vertex base there is no second width difference.
Sandwich the final loss directly, without continuity of any family of
centered volumes as the width goes to infinity. -/
theorem squeeze {v k y a c β e l₁ l₂ E : ℝ}
    (hl : k * (y+c) - e ≤ v)
    (hprefix : E - ((k+a)*(y+c)-v) ≤ l₁+l₂)
    (he : β - e ≤ E) (h₁ : l₁ ≤ e) (h₂ : l₂ ≤ e) :
    β ≤ a*(y+c)+4*e := by
  linarith only [hl, hprefix, he, h₁, h₂]

theorem gap {β : ℝ} (hb : 0 < β)
    (h : ∀ y : ℝ, 0 < y → ∀ ε : ℝ, 0 < ε →
      β ≤ β*(y+β) + 4*ε) : 1 ≤ β := by
  by_contra! he
  have hy : 0 < (1-β)/2 := by linarith
  have hp := mul_pos hb hy
  have hs := h _ hy _ (show 0 < β*((1-β)/2)/8 by linarith)
  linarith only [hs, hp]

end Projection.Three
