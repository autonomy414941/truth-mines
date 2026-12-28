module

public import TruthMines.Results.MetricVoting.Four.Cones
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking positivity of homogeneous quintics

Both scalar inequalities become homogeneous of degree five in four nonnegative
variables. Store the 56 integer coefficients by exponent tuple. Each of the
three substitution formulas is verified as a polynomial identity, so neither
the initial expansions nor the choice of subdivision need to be trusted.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

structure Quintic where
  c0005 : ℤ
  c0014 : ℤ
  c0023 : ℤ
  c0032 : ℤ
  c0041 : ℤ
  c0050 : ℤ
  c0104 : ℤ
  c0113 : ℤ
  c0122 : ℤ
  c0131 : ℤ
  c0140 : ℤ
  c0203 : ℤ
  c0212 : ℤ
  c0221 : ℤ
  c0230 : ℤ
  c0302 : ℤ
  c0311 : ℤ
  c0320 : ℤ
  c0401 : ℤ
  c0410 : ℤ
  c0500 : ℤ
  c1004 : ℤ
  c1013 : ℤ
  c1022 : ℤ
  c1031 : ℤ
  c1040 : ℤ
  c1103 : ℤ
  c1112 : ℤ
  c1121 : ℤ
  c1130 : ℤ
  c1202 : ℤ
  c1211 : ℤ
  c1220 : ℤ
  c1301 : ℤ
  c1310 : ℤ
  c1400 : ℤ
  c2003 : ℤ
  c2012 : ℤ
  c2021 : ℤ
  c2030 : ℤ
  c2102 : ℤ
  c2111 : ℤ
  c2120 : ℤ
  c2201 : ℤ
  c2210 : ℤ
  c2300 : ℤ
  c3002 : ℤ
  c3011 : ℤ
  c3020 : ℤ
  c3101 : ℤ
  c3110 : ℤ
  c3200 : ℤ
  c4001 : ℤ
  c4010 : ℤ
  c4100 : ℤ
  c5000 : ℤ

namespace Quintic

noncomputable def eval (p : Quintic) (x y z u : ℝ) : ℝ :=
    (p.c0005 : ℝ) * u^5 + (p.c0014 : ℝ) * z * u^4 + (p.c0023 : ℝ) * z^2 * u^3 +
    (p.c0032 : ℝ) * z^3 * u^2 + (p.c0041 : ℝ) * z^4 * u + (p.c0050 : ℝ) * z^5 +
    (p.c0104 : ℝ) * y * u^4 + (p.c0113 : ℝ) * y * z * u^3 + (p.c0122 : ℝ) * y * z^2 * u^2 +
    (p.c0131 : ℝ) * y * z^3 * u + (p.c0140 : ℝ) * y * z^4 + (p.c0203 : ℝ) * y^2 * u^3 +
    (p.c0212 : ℝ) * y^2 * z * u^2 + (p.c0221 : ℝ) * y^2 * z^2 * u + (p.c0230 : ℝ) * y^2 * z^3 +
    (p.c0302 : ℝ) * y^3 * u^2 + (p.c0311 : ℝ) * y^3 * z * u + (p.c0320 : ℝ) * y^3 * z^2 +
    (p.c0401 : ℝ) * y^4 * u + (p.c0410 : ℝ) * y^4 * z + (p.c0500 : ℝ) * y^5 +
    (p.c1004 : ℝ) * x * u^4 + (p.c1013 : ℝ) * x * z * u^3 + (p.c1022 : ℝ) * x * z^2 * u^2 +
    (p.c1031 : ℝ) * x * z^3 * u + (p.c1040 : ℝ) * x * z^4 + (p.c1103 : ℝ) * x * y * u^3 +
    (p.c1112 : ℝ) * x * y * z * u^2 + (p.c1121 : ℝ) * x * y * z^2 * u +
    (p.c1130 : ℝ) * x * y * z^3 + (p.c1202 : ℝ) * x * y^2 * u^2 +
    (p.c1211 : ℝ) * x * y^2 * z * u + (p.c1220 : ℝ) * x * y^2 * z^2 +
    (p.c1301 : ℝ) * x * y^3 * u + (p.c1310 : ℝ) * x * y^3 * z + (p.c1400 : ℝ) * x * y^4 +
    (p.c2003 : ℝ) * x^2 * u^3 + (p.c2012 : ℝ) * x^2 * z * u^2 + (p.c2021 : ℝ) * x^2 * z^2 * u +
    (p.c2030 : ℝ) * x^2 * z^3 + (p.c2102 : ℝ) * x^2 * y * u^2 + (p.c2111 : ℝ) * x^2 * y * z * u +
    (p.c2120 : ℝ) * x^2 * y * z^2 + (p.c2201 : ℝ) * x^2 * y^2 * u +
    (p.c2210 : ℝ) * x^2 * y^2 * z + (p.c2300 : ℝ) * x^2 * y^3 + (p.c3002 : ℝ) * x^3 * u^2 +
    (p.c3011 : ℝ) * x^3 * z * u + (p.c3020 : ℝ) * x^3 * z^2 + (p.c3101 : ℝ) * x^3 * y * u +
    (p.c3110 : ℝ) * x^3 * y * z + (p.c3200 : ℝ) * x^3 * y^2 + (p.c4001 : ℝ) * x^4 * u +
    (p.c4010 : ℝ) * x^4 * z + (p.c4100 : ℝ) * x^4 * y + (p.c5000 : ℝ) * x^5

def turn (p : Quintic) : Quintic :=
  ⟨
    p.c0050, p.c0140, p.c0230, p.c0320, p.c0410, p.c0500, p.c1040, p.c1130, p.c1220, p.c1310,
    p.c1400, p.c2030, p.c2120, p.c2210, p.c2300, p.c3020, p.c3110, p.c3200, p.c4010, p.c4100,
    p.c5000, p.c0041, p.c0131, p.c0221, p.c0311, p.c0401, p.c1031, p.c1121, p.c1211, p.c1301,
    p.c2021, p.c2111, p.c2201, p.c3011, p.c3101, p.c4001, p.c0032, p.c0122, p.c0212, p.c0302,
    p.c1022, p.c1112, p.c1202, p.c2012, p.c2102, p.c3002, p.c0023, p.c0113, p.c0203, p.c1013,
    p.c1103, p.c2003, p.c0014, p.c0104, p.c1004, p.c0005⟩

theorem eval_turn (p : Quintic) (x y z u : ℝ) :
    eval (turn p) x y z u = eval p y z u x := by
  simp only [eval, turn]
  ring

def swap (p : Quintic) : Quintic :=
  ⟨
    p.c0005, p.c0014, p.c0023, p.c0032, p.c0041, p.c0050, p.c1004, p.c1013, p.c1022, p.c1031,
    p.c1040, p.c2003, p.c2012, p.c2021, p.c2030, p.c3002, p.c3011, p.c3020, p.c4001, p.c4010,
    p.c5000, p.c0104, p.c0113, p.c0122, p.c0131, p.c0140, p.c1103, p.c1112, p.c1121, p.c1130,
    p.c2102, p.c2111, p.c2120, p.c3101, p.c3110, p.c4100, p.c0203, p.c0212, p.c0221, p.c0230,
    p.c1202, p.c1211, p.c1220, p.c2201, p.c2210, p.c3200, p.c0302, p.c0311, p.c0320, p.c1301,
    p.c1310, p.c2300, p.c0401, p.c0410, p.c1400, p.c0500⟩

theorem eval_swap (p : Quintic) (x y z u : ℝ) :
    eval (swap p) x y z u = eval p y x z u := by
  simp only [eval, swap]
  ring

def add (p : Quintic) : Quintic :=
  ⟨
    p.c0005, p.c0014, p.c0023, p.c0032, p.c0041, p.c0050, p.c0104 + p.c1004, p.c0113 + p.c1013,
    p.c0122 + p.c1022, p.c0131 + p.c1031, p.c0140 + p.c1040, p.c0203 + p.c1103 + p.c2003,
    p.c0212 + p.c1112 + p.c2012, p.c0221 + p.c1121 + p.c2021, p.c0230 + p.c1130 + p.c2030,
    p.c0302 + p.c1202 + p.c2102 + p.c3002, p.c0311 + p.c1211 + p.c2111 + p.c3011,
    p.c0320 + p.c1220 + p.c2120 + p.c3020, p.c0401 + p.c1301 + p.c2201 + p.c3101 + p.c4001,
    p.c0410 + p.c1310 + p.c2210 + p.c3110 + p.c4010,
    p.c0500 + p.c1400 + p.c2300 + p.c3200 + p.c4100 + p.c5000, p.c1004, p.c1013, p.c1022,
    p.c1031, p.c1040, p.c1103 + 2 * p.c2003, p.c1112 + 2 * p.c2012, p.c1121 + 2 * p.c2021,
    p.c1130 + 2 * p.c2030, p.c1202 + 2 * p.c2102 + 3 * p.c3002,
    p.c1211 + 2 * p.c2111 + 3 * p.c3011, p.c1220 + 2 * p.c2120 + 3 * p.c3020,
    p.c1301 + 2 * p.c2201 + 3 * p.c3101 + 4 * p.c4001,
    p.c1310 + 2 * p.c2210 + 3 * p.c3110 + 4 * p.c4010,
    p.c1400 + 2 * p.c2300 + 3 * p.c3200 + 4 * p.c4100 + 5 * p.c5000, p.c2003, p.c2012, p.c2021,
    p.c2030, p.c2102 + 3 * p.c3002, p.c2111 + 3 * p.c3011, p.c2120 + 3 * p.c3020,
    p.c2201 + 3 * p.c3101 + 6 * p.c4001, p.c2210 + 3 * p.c3110 + 6 * p.c4010,
    p.c2300 + 3 * p.c3200 + 6 * p.c4100 + 10 * p.c5000, p.c3002, p.c3011, p.c3020,
    p.c3101 + 4 * p.c4001, p.c3110 + 4 * p.c4010, p.c3200 + 4 * p.c4100 + 10 * p.c5000, p.c4001,
    p.c4010, p.c4100 + 5 * p.c5000, p.c5000⟩

theorem eval_add (p : Quintic) (x y z u : ℝ) :
    eval (add p) x y z u = eval p (x+y) y z u := by
  simp only [eval, add]
  push_cast
  ring

def leaf (p : Quintic) (_ : Unit) : Bool :=
    decide (0 ≤ p.c0005) && decide (0 ≤ p.c0014) && decide (0 ≤ p.c0023) && decide (0 ≤ p.c0032) &&
    decide (0 ≤ p.c0041) && decide (0 ≤ p.c0050) && decide (0 ≤ p.c0104) && decide (0 ≤ p.c0113) &&
    decide (0 ≤ p.c0122) && decide (0 ≤ p.c0131) && decide (0 ≤ p.c0140) && decide (0 ≤ p.c0203) &&
    decide (0 ≤ p.c0212) && decide (0 ≤ p.c0221) && decide (0 ≤ p.c0230) && decide (0 ≤ p.c0302) &&
    decide (0 ≤ p.c0311) && decide (0 ≤ p.c0320) && decide (0 ≤ p.c0401) && decide (0 ≤ p.c0410) &&
    decide (0 ≤ p.c0500) && decide (0 ≤ p.c1004) && decide (0 ≤ p.c1013) && decide (0 ≤ p.c1022) &&
    decide (0 ≤ p.c1031) && decide (0 ≤ p.c1040) && decide (0 ≤ p.c1103) && decide (0 ≤ p.c1112) &&
    decide (0 ≤ p.c1121) && decide (0 ≤ p.c1130) && decide (0 ≤ p.c1202) && decide (0 ≤ p.c1211) &&
    decide (0 ≤ p.c1220) && decide (0 ≤ p.c1301) && decide (0 ≤ p.c1310) && decide (0 ≤ p.c1400) &&
    decide (0 ≤ p.c2003) && decide (0 ≤ p.c2012) && decide (0 ≤ p.c2021) && decide (0 ≤ p.c2030) &&
    decide (0 ≤ p.c2102) && decide (0 ≤ p.c2111) && decide (0 ≤ p.c2120) && decide (0 ≤ p.c2201) &&
    decide (0 ≤ p.c2210) && decide (0 ≤ p.c2300) && decide (0 ≤ p.c3002) && decide (0 ≤ p.c3011) &&
    decide (0 ≤ p.c3020) && decide (0 ≤ p.c3101) && decide (0 ≤ p.c3110) && decide (0 ≤ p.c3200) &&
    decide (0 ≤ p.c4001) && decide (0 ≤ p.c4010) && decide (0 ≤ p.c4100) && decide (0 ≤ p.c5000)

def Good (p : Quintic) : Prop :=
  ∀ x y z u : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ u → 0 ≤ eval p x y z u

private theorem leaf_good (p : Quintic) (w : Unit) (h : leaf p w = true) : Good p := by
  simp only [leaf, Bool.and_eq_true, decide_eq_true_eq] at h
  iterate 55 obtain ⟨h, _⟩ := h
  intro x y z u hx hy hz hu
  unfold eval
  positivity

theorem verify (t : Tree Unit) (p : Quintic)
    (h : Tree.check turn swap add leaf t p = true) : Good p := by
  refine Tree.sound turn swap add leaf Good ?_ ?_ ?_ leaf_good t p h
  · intro q hq x y z u hx hy hz hu
    simpa only [eval_turn] using hq u x y z hu hx hy hz
  · intro q hq x y z u hx hy hz hu
    simpa only [eval_swap] using hq y x z u hy hx hz hu
  · intro q hl hr x y z u hx hy hz hu
    rcases le_total y x with hxy | hyx
    · simpa only [eval_add, sub_add_cancel] using hl (x-y) y z u (sub_nonneg.mpr hxy) hy hz hu
    · simpa only [eval_add, eval_swap, sub_add_cancel] using
        hr (y-x) x z u (sub_nonneg.mpr hyx) hx hz hu

end Quintic

end TruthMines.MetricVoting.Four
