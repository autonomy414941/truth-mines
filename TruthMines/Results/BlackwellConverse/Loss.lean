module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Local log losses for Blackwell's binary multiplying channel

At a given local history let `x` be the fraction of private messages that next
send one. A terminal predicts its own bit and, only if sending one, the other
bit. The latter is then the common output. These predictions are for the
converse only.

The local prediction of the other bit enters the expected loss multiplied
by `x`. We interpolate this product, so the two-terminal bound can be
checked just on pairs of endpoints.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Converse

open Real

/-- Two possible log losses in nats. -/
structure Loss where
  zero : ℝ
  one : ℝ

def Loss.atBit (p : Loss) (u : Bool) : ℝ := if u then p.one else p.zero

def Loss.mean (p : Loss) (x : ℝ) : ℝ := (1 - x) * p.zero + x * p.one

structure Loss.Valid (p : Loss) : Prop where
  kraft : exp (-p.zero) + exp (-p.one) ≤ 1
  zero_le : p.zero ≤ 8
  one_le : p.one ≤ 8

theorem Loss.Valid.bounds {p : Loss} (hp : p.Valid) (u : Bool) :
    0 ≤ p.atBit u ∧ p.atBit u ≤ 8 := by
  have ha := hp.kraft
  have h₀ : exp (-p.zero) ≤ 1 := by linarith [exp_pos (-p.one)]
  have h₁ : exp (-p.one) ≤ 1 := by linarith [exp_pos (-p.zero)]
  cases u
  · exact ⟨neg_nonpos.mp (exp_le_one_iff.mp h₀), hp.zero_le⟩
  · exact ⟨neg_nonpos.mp (exp_le_one_iff.mp h₁), hp.one_le⟩

def Loss.mix (p q : Loss) (a b : ℝ) : Loss :=
  ⟨a * p.zero + b * q.zero, a * p.one + b * q.one⟩

theorem Loss.Valid.mix {p q : Loss} (hp : p.Valid) (hq : q.Valid)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    (p.mix q a b).Valid := by
  have hc (x y : ℝ) : exp (-(a * x + b * y)) ≤ a * exp (-x) + b * exp (-y) := by
    rw [show -(a * x + b * y) = a * -x + b * -y by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb h
  constructor
  · refine (add_le_add (hc p.zero q.zero) (hc p.one q.one)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hp.kraft ha, mul_le_mul_of_nonneg_left hq.kraft hb]
  · simp only [Loss.mix]
    linarith [mul_le_mul_of_nonneg_left hp.zero_le ha, mul_le_mul_of_nonneg_left hq.zero_le hb]
  · simp only [Loss.mix]
    linarith [mul_le_mul_of_nonneg_left hp.one_le ha, mul_le_mul_of_nonneg_left hq.one_le hb]

structure Forecast where
  own : Loss
  recv : Loss

def Forecast.Valid (p : Forecast) : Prop := p.own.Valid ∧ p.recv.Valid

/-- Expected charge to a terminal whose input has parameter `x` when the
other input has parameter `y` and the two inputs are independent. -/
def charge (w x : ℝ) (p : Forecast) (y : ℝ) : ℝ :=
  w * p.own.mean x + (1 - w) * x * p.recv.mean y

def bill (w x : ℝ) (p : Forecast) (y : ℝ) (q : Forecast) : ℝ :=
  charge w x p y + charge w y q x

/-- A single rule must work for all pairs, and sees only its local parameter. -/
structure Rule (w cap : ℝ) where
  predict : ℝ → Forecast
  valid : ∀ x, 0 ≤ x → x ≤ 1 → (predict x).Valid
  bound : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    bill w x (predict x) y (predict y) ≤ cap

/-- Interpolate the receiving losses with weights proportional to the
probability of listening at each endpoint. At zero they are unused. -/
theorem interpolate {l r x : ℝ} {own p q : Loss} (hl : 0 ≤ l)
    (hlx : l ≤ x) (hxr : x ≤ r) (ho : own.Valid) (hp : p.Valid) (hq : q.Valid) :
    ∃ f : Forecast, f.Valid ∧ ∀ (w y : ℝ) (g : Forecast),
      bill w x f y g ≤ max (bill w l ⟨own, p⟩ y g) (bill w r ⟨own, q⟩ y g) := by
  rcases hlx.eq_or_lt with he | hlt
  · subst x
    exact ⟨⟨own, p⟩, ⟨ho, hp⟩, fun _ _ _ ↦ le_max_left ..⟩
  have hx : 0 < x := hl.trans_lt hlt
  have hr : 0 < r - l := sub_pos.mpr (hlt.trans_le hxr)
  let a := (r - x) / (r - l)
  let b := (x - l) / (r - l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxr) hr.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlt.le) hr.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have habx : a * l + b * r = x := by unfold a b; field_simp; ring
  let c := a * l / x
  let d := b * r / x
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hb (hx.le.trans hxr)) hx.le
  have hcd : c + d = 1 := by rw [show c + d = (a*l + b*r)/x from (add_div ..).symm,
    habx, div_self hx.ne']
  refine ⟨⟨own, p.mix q c d⟩, ⟨ho, hp.mix hq hc hd hcd⟩, ?_⟩
  intro w y g
  let L := bill w l ⟨own, p⟩ y g
  let R := bill w r ⟨own, q⟩ y g
  have hxc : x*c = a*l := by unfold c; field_simp
  have hxd : x*d = b*r := by unfold d; field_simp
  have he : bill w x ⟨own, p.mix q c d⟩ y g = a * L + b * R := by
    simp only [L, R, bill, charge, Loss.mean, Loss.mix]
    linear_combination
      ((1-w)*(1-y)*p.zero) * hxc + ((1-w)*y*p.one) * hxc +
      ((1-w)*(1-y)*q.zero) * hxd + ((1-w)*y*q.one) * hxd -
      (w*(own.one-own.zero)+(1-w)*y*(g.recv.one-g.recv.zero))*habx -
      (w*own.zero + w*((1-y)*g.own.zero+y*g.own.one)+(1-w)*y*g.recv.zero)*hab
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left L R) ha)
    (mul_le_mul_of_nonneg_left (le_max_right L R) hb)).trans ?_
  rw [← add_mul, hab, one_mul]

end TruthMines.BMC.Converse
