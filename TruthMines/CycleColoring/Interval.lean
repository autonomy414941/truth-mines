module

public import TruthMines.CycleColoring.Recursion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# The scalar equation for interval weights

Write C₁ = t C(tx), D = (C − C₁)/(1−t). The coefficient of C in
each positive degree of the equation below is strictly positive.
It will be important that uniqueness works on any alphabet, even with
an extra letter added to all the variables at once.
-/

@[expose] public noncomputable section

namespace TruthMines.CycleColoring

open Series

structure Tuning (q : ℕ) where
  t : ℝ
  pos : 0 < t
  lt : t < 1
  card : q * t = (1 + t)^2

namespace Tuning

variable {q : ℕ} (p : Tuning q) {α : Type}

theorem exists_tuning (hq : 5 ≤ q) : Nonempty (Tuning q) := by
  let d := (q : ℝ) - 2
  have hd : 3 ≤ d := by
    have h : (5 : ℝ) ≤ q := by exact_mod_cast hq
    unfold d
    linarith
  let b := Real.sqrt (d^2 - 4)
  have he : b^2 = d^2 - 4 := Real.sq_sqrt (by nlinarith)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  refine ⟨⟨(d - b) / 2, by nlinarith, by nlinarith, ?_⟩⟩
  rw [show (q : ℝ) = d + 2 by unfold d; ring]
  nlinarith

def s := 1 - p.t
def a := p.t / (1 + p.t)

theorem spos : 0 < p.s := sub_pos.mpr p.lt
theorem apos : 0 < p.a := div_pos p.pos (add_pos one_pos p.pos)
theorem tn : p.t ≠ 0 := p.pos.ne'
theorem sn : p.s ≠ 0 := p.spos.ne'
theorem an : p.a ≠ 0 := p.apos.ne'

theorem tune : q * p.a = 1 + p.t := by
  have := p.pos
  unfold a
  field_simp
  nlinarith [p.card]

theorem pow_lt {n : ℕ} (hn : 0 < n) : p.t ^ n < 1 :=
  pow_lt_one₀ p.pos.le p.lt hn.ne'

/-- The transformation C(x) ↦ t C(tx). -/
def shift (c : Series α) : Series α := p.t • scale p.t c

def back (c : Series α) : Series α := p.t⁻¹ • scale p.t⁻¹ c

def D (c : Series α) : Series α := p.s⁻¹ • (c - p.shift c)

variable {c d : Series α}

@[simp] theorem cf_shift (w : List α) (c : Series α) :
    cf (p.shift c) w = p.t ^ (w.length+1) * cf c w := by
  simp [shift, pow_succ]; ring

@[simp] theorem cf_back (w : List α) (c : Series α) :
    cf (p.back c) w = p.t⁻¹ ^ (w.length+1) * cf c w := by
  simp [back, pow_succ]; ring

@[simp] theorem shift_back (c : Series α) : p.shift (p.back c) = c := by
  simp [shift, back, scale_scale, p.tn, smul_smul]

@[simp] theorem back_shift (c : Series α) : p.back (p.shift c) = c := by
  simp [shift, back, scale_scale, p.tn, smul_smul]

theorem D_id (c : Series α) : p.s • p.D c = c - p.shift c := by
  simp [D, smul_smul, p.sn]

@[simp] theorem D_nil (hc : cf c [] = 1) : cf (p.D c) [] = 1 := by
  simp [D, hc]
  exact inv_mul_cancel₀ p.sn

theorem cf_D (c : Series α) (w : List α) :
    cf (p.D c) w = p.s⁻¹ * (1 - p.t ^ (w.length+1)) * cf c w := by
  simp only [D, cf_smul, cf_sub, cf_shift]; ring

theorem shift_diff (c : Series α) : p.shift c - p.shift (p.shift c) =
    (p.s * p.t) • scale p.t (p.D c) := by
  rw [mul_comm, mul_smul, ← scale_smul, D_id, map_sub, smul_sub]
  rfl

/-- A list of linear forms, one per color. -/
structure Letters (X : Fin q → Series α) : Prop where
  zero (i : Fin q) : cf (X i) [] = 0
  linear (i : Fin q) : scale p.t (X i) = p.t • X i

variable {X : Fin q → Series α}

theorem Letters.backward (h : p.Letters X) (i : Fin q) :
    scale p.t⁻¹ (X i) = p.t⁻¹ • X i := by
  have e := congrArg (scale p.t⁻¹) (h.linear i)
  rw [scale_scale, inv_mul_cancel₀ p.tn, scale_one, scale_smul] at e
  conv_rhs => rw [e, smul_smul, inv_mul_cancel₀ p.tn, one_smul]

/-- The two equivalent placements of the letter x are useful on opposite
sides of a matrix factorization. -/
def term (x c : Series α) : Series α := (1 + x * c)⁻¹ * x

theorem term_alt {x : Series α} (hx : cf x [] = 0) (c : Series α) :
    term x c = x * (1 + c * x)⁻¹ := by
  have h : (1 + x * c) * x = x * (1 + c * x) := by
    simp [add_mul, mul_add, mul_assoc]
  have hc : cf (1 + x * c) [] = 1 := by simp [hx]
  have hc' : cf (1 + c * x) [] = 1 := by simp [hx]
  unfold term
  conv_rhs => rw [← inv_mul_cancel hc (x * _), ← mul_assoc (1 + x * c), h,
    mul_assoc x, mul_inv hc', mul_one]

@[simp] theorem term_nil {x : Series α} (hx : cf x [] = 0) (c : Series α) :
    cf (term x c) [] = 0 := by simp [term, hx]

def residual (X : Fin q → Series α) (c : Series α) : Series α :=
  (scale p.t (p.D c))⁻¹ - (p.D c)⁻¹ -
    (p.s * p.a) • ∑ i, term (X i) (p.shift c)

structure Solves (X : Fin q → Series α) (c : Series α) : Prop where
  one : cf c [] = 1
  eqn : (scale p.t (p.D c))⁻¹ = (p.D c)⁻¹ +
    (p.s * p.a) • ∑ i, term (X i) (p.shift c)

theorem solves_iff : p.Solves X c ↔ cf c [] = 1 ∧ p.residual X c = 0 := by
  rw [residual, sub_eq_zero, sub_eq_iff_eq_add']
  exact ⟨fun h => ⟨h.one, h.eqn⟩, fun h => ⟨h.1, h.2⟩⟩

theorem term_congr {x : Series α} (hx : cf x [] = 0) (w : List α)
    (h : Agree w.length c d) :
    cf (term x (p.shift c)) w = cf (term x (p.shift d)) w := by
  have ha : Agree w.length (1 + x * p.shift c) (1 + x * p.shift d) := by
    have hs : Agree w.length (p.shift c) (p.shift d) :=
      fun z hz => by rw [cf_shift, cf_shift, h z hz]
    have hm := (show Agree w.length x x from fun _ _ => rfl).mul hs
    exact fun z hz => by rw [cf_add, cf_add, hm z hz]
  have hi := ha.inv (by simp [hx]) (by simp [hx])
  apply sub_eq_zero.mp
  rw [term, term, ← cf_sub, ← sub_mul, hi.diff_mul _ _ le_rfl, hx, mul_zero]

theorem triangular (hX : p.Letters X) :
    Triangular (p.residual X) (fun n => (1 - p.t ^ n) * p.s⁻¹ * (1 - p.t ^ (n + 1))) := by
  constructor
  · intro c hc
    simp [residual, hX.zero, p.D_nil hc]
  · intro n hn
    have := sub_pos.mpr (p.pow_lt hn)
    have := sub_pos.mpr (p.pow_lt (Nat.succ_pos n))
    have := p.spos
    positivity
  · intro c d hc hd w h
    have ha : Agree w.length (p.D c) (p.D d) :=
      fun z hz => by rw [cf_D, cf_D, h z hz]
    have he := (ha.scale p.t).inv_diff (by simp [p.D_nil hc]) (by simp [p.D_nil hd]) w le_rfl
    have he' := ha.inv_diff (p.D_nil hc) (p.D_nil hd) w le_rfl
    have ht : ∀ i, cf (term (X i) (p.shift c)) w = cf (term (X i) (p.shift d)) w :=
      fun i => p.term_congr (hX.zero i) w h
    simp only [residual, cf_sub, cf_smul, cf_sum, ht]
    simp only [cf_scale, cf_D] at he he'
    linarith

theorem solve (hX : p.Letters X) : ∃ c, p.Solves X c := by
  simpa only [p.solves_iff] using (p.triangular hX).solve

theorem unique (hX : p.Letters X) (hc : p.Solves X c) (hd : p.Solves X d) : c = d :=
  (p.triangular hX).unique hc.one hd.one ((p.solves_iff.mp hc).2) ((p.solves_iff.mp hd).2)

end Tuning
end TruthMines.CycleColoring
