module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExitGeometry

/-!
# A summable winding allowance at every positive terminal size

The winding error t^4 exp(-ct) can initially increase under doubling.
The quartic profile below bounds the sum over an arbitrary sequence
of scales increasing at least twofold. It needs no lower cutoff on ct.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

open WilsonSlabExit

def cubic (x : ℝ) := 128 / 5 * (1 + x + x^2/2 + x^3/6)

def profile (x : ℝ) := (x^4 + cubic x) * Real.exp (-x)

variable {x y : ℝ}

theorem cubic_nonneg (hx : 0 ≤ x) : 0 ≤ cubic x := by
  unfold cubic
  positivity

theorem profile_nonneg (hx : 0 ≤ x) : 0 ≤ profile x := by
  unfold profile cubic
  positivity

theorem cubic_shift (hx : 0 ≤ x) (hy : x ≤ y) :
    (x+y)^4 + cubic (x+y) ≤ cubic x * Real.exp y := by
  have hy' := hx.trans hy
  have he : 1 + y + y^2/2 + y^3/6 + y^4/24 ≤ Real.exp y := by
    convert Real.sum_le_exp_of_nonneg hy' 5 using 1
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2*x) (by linarith : 2*x ≤ x+y) 4
  have hw : 0 ≤ (128:ℝ) / 5 * ((x+x^2/2+x^3/6)*y^4/24 +
      (x^2/2+x^3/6)*y^3/6 + x^3/6*y^2/2) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left he (cubic_nonneg hx))
  unfold cubic
  linarith only [ht, hw]

theorem profile_step (hx : 0 ≤ x) (hy : 2*x ≤ y) :
    x^4 * Real.exp (-x) + profile y ≤ profile x := by
  have h := cubic_shift hx (show x ≤ y-x by linarith)
  rw [add_sub_cancel] at h
  have hf := mul_le_mul_of_nonneg_right h (Real.exp_pos (-y)).le
  rw [mul_assoc, ← Real.exp_add, show y-x + -y = -x by ring] at hf
  unfold profile
  linarith only [hf]

namespace Geometry

variable (P : Geometry)

def volume (s : ℕ) := ((P.n:ℝ)*s) * ((P.m:ℝ)*s)^3

def size (c : ℝ) (s : ℕ) := c * ((P.n:ℝ)*s)

/-- The short shape has volume V and minimum side n s. -/
def loss (C c : ℝ) (s : ℕ) := 4*C*P.volume s * Real.exp (-P.size c s)

/-- A budget for all steps from the indicated scale upwards. -/
def reserve (C c : ℝ) (s : ℕ) :=
  (4*C*P.n*(P.m:ℝ)^3 / (c*P.n)^4) * profile (P.size c s)

variable {C c : ℝ} {s d : ℕ}

theorem reserve_nonneg (hC : 0 ≤ C) (hc : 0 ≤ c) : 0 ≤ P.reserve C c s := by
  have hs : 0 ≤ P.size c s := by unfold size; positivity
  exact mul_nonneg (by positivity) (profile_nonneg hs)

theorem budget (hC : 0 ≤ C) (hc : 0 < c) (hd : 2 ≤ d) :
    P.loss C c s + P.reserve C c (d*s) ≤ P.reserve C c s := by
  have hn : (0:ℝ) < P.n := by exact_mod_cast P.hn
  have hs : 0 ≤ P.size c s := by unfold size; positivity
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hm : 2*P.size c s ≤ P.size c (d*s) := by
    apply (mul_le_mul_of_nonneg_right hd' hs).trans
    simp only [size, Nat.cast_mul]
    exact le_of_eq (by ring)
  have hp := mul_le_mul_of_nonneg_left (profile_step hs hm)
    (by positivity : 0 ≤ 4*C*P.n*(P.m:ℝ)^3 / (c*P.n)^4)
  rw [mul_add] at hp
  unfold reserve
  refine le_trans (le_of_eq (congrArg (· + _) ?_)) hp
  unfold loss volume size
  field_simp

/-- Keep the actual minimum side of the long geometry. -/
def tight (C c : ℝ) (s : ℕ) :=
  2 * (C*P.volume s * Real.exp (-P.size c s)) +
  C*(2*P.volume s) * Real.exp (-(c * ((min (2*P.n) P.m : ℕ) : ℝ) * s))

theorem tight_le_loss (hC : 0 ≤ C) (hc : 0 ≤ c) :
    P.tight C c s ≤ P.loss C c s := by
  have hz : 0 ≤ P.volume s := by unfold volume; positivity
  have hn : (P.n:ℝ) ≤ (min (2*P.n) P.m : ℕ) := by
    exact_mod_cast le_min (by omega : P.n ≤ 2*P.n) P.hm
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn hc) (Nat.cast_nonneg (α := ℝ) s)))
  rw [mul_assoc c (P.n:ℝ)] at he
  unfold tight loss size
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*(2*P.volume s))]

/-- One common free energy on the two geometries. -/
theorem match_winding {A B : Pair} {v : ℝ}
    (h : |Real.log A.small - v*P.volume s - Real.log B.small|
        ≤ C*P.volume s * Real.exp (-P.size c s))
    (g : |Real.log A.big - v*(2*P.volume s) - Real.log B.big|
        ≤ C*(2*P.volume s) * Real.exp (-(c * ((min (2*P.n) P.m : ℕ) : ℝ) * s))) :
    Match A B (P.tight C c s) := by
  rw [show v*(2*P.volume s) = 2*(v*P.volume s) by ring] at g
  exact Match.of_absolute h g le_rfl

end Geometry

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge
