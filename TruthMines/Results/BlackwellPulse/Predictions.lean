module

public import TruthMines.Results.BlackwellPulse.Curvature
public import TruthMines.Results.BlackwellPulse.Holder

/-!
# Predictions at moment order k

Use the fair amplitude on the left. On the right reserve an
amplitude 16/k for output zero when the split is nearly fair,
and 3/4 otherwise. Its cost in the k-th moment is negligible
near the center and covered by curvature everywhere else.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.BMC.Perfect (Fraction prob listen)

def small (k : ℕ) := (k:ℝ)⁻¹
def loss (k : ℕ) := (16 * small k)^k
def charge (k : ℕ) := (1/2 : ℝ) - loss k

structure Large (k : ℕ) : Prop where
  size : 32 ≤ k
  off : 2 * (3/4:ℝ)^k ≤ (small k)^3

variable {k : ℕ} (h : Large k)

namespace Large

include h

theorem two : 1 < k := lt_of_lt_of_le (by decide : 1 < 32) h.size

theorem pos : 0 < small k := inv_pos.mpr (Nat.cast_pos.mpr (zero_lt_one.trans h.two))

theorem upper : small k ≤ 1/32 := by
  rw [small,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h.size)

theorem low_loss : loss k ≤ 1/4 := by
  calc
    _ ≤ (1/2:ℝ)^k := pow_le_pow_left₀ (mul_nonneg (by norm_num) h.pos.le)
      (by linarith [h.upper]) _
    _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h.two
    _ = _ := by norm_num

theorem charge_pos : 0 < charge k := by unfold charge; linarith [h.low_loss]

end Large

private def fair (k : ℕ) := (1/2:ℝ)^small k

private def reserve (k : ℕ) (y : ℝ) := if |y-1/2| ≤ small k then 16*small k else 3/4

private def predict (k : ℕ) (y : ℝ) (e : Bool) :=
  if e then 1 - (reserve k y)^k else reserve k y

private theorem reserve_nonneg (k : ℕ) (y : ℝ) : 0 ≤ reserve k y := by
  unfold reserve small
  split <;> positivity

include h

private theorem left_valid : Moments.Valid k (fun _ ↦ fair k) := by
  have he : fair k ^ k = 1/2 := rpow_inv_natCast_pow (by norm_num) (by have := h.two; omega)
  exact ⟨fun _ ↦ by unfold fair; positivity,by rw [he]; norm_num⟩

private theorem left_eq : fair k ^ (k-1) = (2:ℝ)^small k / 2 := by
  have hn := h.two
  have he : fair k ^ k = 1/2 := rpow_inv_natCast_pow (by norm_num) (by omega)
  have hp : fair k = 1/(2:ℝ)^small k := by
    rw [fair,div_rpow (by norm_num) (by norm_num),one_rpow]
  have ht : fair k ^ (k-1) * fair k = 1/2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    exact he
  rw [hp,mul_one_div] at ht
  rw [hp]
  exact ((div_eq_iff (by positivity)).mp ht).trans (by ring)

private theorem right_valid (y : ℝ) : Moments.Valid k (predict k y) := by
  have hn := reserve_nonneg k y
  have hu : reserve k y ≤ 1 := by unfold reserve; split <;> linarith [h.upper]
  have hp := pow_le_one₀ hn hu (n := k)
  have hs : 1 - reserve k y ^ k ≤ 1 := sub_le_self _ (pow_nonneg hn _)
  constructor
  · intro d
    cases d
    · exact hn
    exact sub_nonneg.mpr hp
  simp only [predict,Bool.false_eq_true,ite_false,ite_true]
  have hh := pow_le_pow_of_le_one (sub_nonneg.mpr hp) hs (Nat.le_of_lt h.two)
  rw [pow_one] at hh
  linarith

private theorem silent {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    charge k ≤ (1-y)^(1+small k) + y^(1+small k) * reserve k y := by
  have hv := power_estimate h.pos (sub_nonneg.mpr hy')
  have hu := power_estimate h.pos hy
  have hh := mul_le_mul_of_nonneg_right hu (reserve_nonneg k y)
  have hc : charge k ≤ 1/2 := sub_le_self _ (by unfold loss small; positivity)
  refine hc.trans (le_trans ?_ (add_le_add hv hh))
  unfold reserve
  split
  · rename_i he
    obtain ⟨hl,hr⟩ := abs_le.mp he
    have hz : 1/8 ≤ y-small k := by linarith [h.upper]
    linarith only [mul_le_mul_of_nonneg_right hz h.pos.le,hr]
  linarith [h.upper]

private theorem listening {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    charge k ≤ (1-y)^(1+small k)*fair k^(k-1) +
      y^(1+small k)*(fair k^(k-1) * (1-(reserve k y)^k)) := by
  have hh : y^(1+small k)*fair k^(k-1) ≤ 1 := by
    have h₀ : fair k ≤ 1 := rpow_le_one (by norm_num) (by norm_num) h.pos.le
    have h₁ := rpow_le_one hy hy' (by linarith [h.pos] : 0 ≤ 1+small k)
    have h₂ : 0 ≤ fair k := by unfold fair; positivity
    simpa using mul_le_mul h₁ (pow_le_one₀ h₂ h₀ (n := k-1)) (pow_nonneg h₂ _) zero_le_one
  have hd := mul_le_mul_of_nonneg_right hh (pow_nonneg (reserve_nonneg k y) k)
  have hc := curvature h.pos hy hy'
  have hu : 1/2 + small k * (y-1/2)^2 / 2 ≤
      (1-y)^(1+small k)*fair k^(k-1) + y^(1+small k)*fair k^(k-1) := by
    rw [left_eq h]
    linarith only [hc]
  have he : reserve k y ^ k ≤ loss k + small k * (y-1/2)^2 / 2 := by
    unfold reserve
    split
    · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg h.pos.le (sq_nonneg _)) (by norm_num))
    rename_i hr
    have hi := pow_le_pow_left₀ h.pos.le (le_of_not_ge hr) 2
    rw [sq_abs] at hi
    have hn : 0 ≤ loss k := by unfold loss small; positivity
    linarith only [hn,h.off,mul_le_mul_of_nonneg_left hi h.pos.le]
  unfold charge
  linarith only [hu,hd,he]

private def rule (h : Large k) : Moments.Rule k where
  exponent := 1+small k
  pos := by linarith [h.pos]
  base := charge k
  nonneg := h.charge_pos.le
  alpha := fun _ ↦ fair k
  beta := fun y ↦ predict k y
  fixed := left_valid h
  valid y := right_valid h y
  bound := by
    intro y d
    cases d
    · simpa only [Fintype.sum_bool,prob,listen,predict,Bool.false_eq_true,ite_true,ite_false,
        one_pow,one_mul,mul_one,add_comm] using silent h y.property.1 y.property.2
    simpa only [Fintype.sum_bool,prob,listen,predict,Bool.false_eq_true,ite_true,ite_false,
      mul_one,add_comm] using listening h y.property.1 y.property.2

theorem rule_exists :
    ∃ r : Moments.Rule k, r.exponent = 1+small k ∧ r.base = charge k := ⟨rule h,rfl,rfl⟩


end TruthMines.BMC.Pulse
