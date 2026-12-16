module

public import TruthMines.HighGirthDegeneracy.Ordering

/-!
# Explicit bounds for degenerate graphs with large girth
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.HighGirthDegeneracy

variable {V : Type*}


open SimpleGraph

variable [Fintype V] {G : SimpleGraph V} {d k l t : ℕ}

private theorem roundUp {r : ℕ} (hr : 0 < r) (le : r ≤ d) :
    d ≤ (d / r + 1) * r ∧ (d / r + 1) * r ≤ 2*d := by
  constructor
  · rw [mul_comm]
    exact (Nat.lt_mul_div_succ d hr).le
  · rw [add_mul, one_mul]
    have := Nat.div_mul_le_self d r
    omega

/-- An explicit threshold for saving a factor of l at depth k. -/
def threshold (k l : ℕ) : ℕ :=
  let t := 192*l*(4*(k+1)*l)^k
  4*2^t*t

/-- At girth at least 2k+5 and order at most 2^(d^k), the chromatic number
is o(d) for fixed positive k. Any saving factor l is allowed above the threshold. -/
theorem sublinear (hk : 0 < k) (hl : 0 < l) (big : threshold k l ≤ d)
    (deg : Degenerate G d) (girth : (↑(2*k+5) : ℕ∞) ≤ G.egirth)
    (size : Fintype.card V ≤ 2^(d^k)) : G.Colorable (d/l) := by
  let b := 4*(k+1)*l
  let t := 192*l*b^k
  have hb : 0 < b := by unfold b; positivity
  have ht : 0 < t := by unfold t; positivity
  change 4*2^t*t ≤ d at big
  have td := (Nat.le_mul_of_pos_left t (by positivity : 0 < 4*2^t)).trans big
  have bt : b ≤ t := (Nat.le_self_pow hk.ne' b).trans (Nat.le_mul_of_pos_left _ (by positivity))
  let m := d/t+1
  let s := d/b+1
  have large : 4*2^t ≤ m :=
    ((Nat.le_div_iff_mul_le ht).mpr big).trans (Nat.le_succ _)
  obtain ⟨bound, cap⟩ : d ≤ m*t ∧ m*t ≤ 2*d := roundUp ht td
  obtain ⟨step, cost⟩ : d ≤ s*b ∧ s*b ≤ 2*d := roundUp hb (bt.trans td)
  have pay : 48*m*b^k + k*s ≤ d/l := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    unfold t at cap
    unfold b at cost
    nlinarith only [cap, cost, Nat.zero_le (l*s)]
  apply deg.ordered girth
  intro A tree limit
  exact (OrderData.single tree limit large bound (ht.trans_le td) size
    (by rw [mul_comm]; exact step : d ≤ b*s)).mono (Subset.refl _) pay
/-- Base of the logarithm in the iterated estimate for graphs of order 2^(d^k)
or smaller. Two more units of girth allow one extra predecessor level. -/
def logBase (k : ℕ) : ℕ := 16*(2*(k+1))^(k+1)

private theorem scale {b : ℕ} (ht : 0 < t)
    (le : (16*b^(k+1))^t ≤ d) :
    4*2^t*(b^t*t) ≤ d ∧ (b^t)^(k+1) ≤ d := by
  rw [mul_pow, ← pow_mul, mul_comm (k+1) t, pow_mul] at le
  refine ⟨le_trans ?_ le, (Nat.le_mul_of_pos_left _ (by positivity)).trans le⟩
  have ben : 4*2^t*t ≤ 16^t := by
    calc
      _ ≤ 4^t*2^t*2^t :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' 4)) Nat.lt_two_pow_self.le
      _ = 16^t := by rw [← mul_pow, ← mul_pow]; rfl
  calc
    _ = 4*2^t*t*b^t := by ring
    _ ≤ _ := Nat.mul_le_mul ben (Nat.le_self_pow (by omega) _)

private theorem residual_cost {b m : ℕ} (sep : 2*(k+1) = b)
    (pos : 0 < m*t) (cap : b^t*m*t ≤ 2*d) :
    (96*(b^t*m)*b^(k+1) + (k+1)^t*(m*t+1))*t ≤ (192*b^(k+1)+4)*d := by
  have leftover : (k+1)^t*(m*t+1)*t ≤ 4*d := by
    have low : t*(k+1)^t ≤ b^t := by
      rw [← sep, mul_pow]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    calc
      _ = t*(k+1)^t*(m*t+1) := by ring
      _ ≤ b^t*(2*(m*t)) := Nat.mul_le_mul low (by omega)
      _ ≤ 4*d := by nlinarith only [cap]
  nlinarith only [leftover, Nat.mul_le_mul_right (96*b^(k+1)) cap]

/-- At girth at least 2k+7 and order at most 2^(d^k), the chromatic number
is O_k(d/log d). The conclusion uses integer division and the floor logarithm. -/
theorem logarithmic (big : logBase k ≤ d)
    (deg : Degenerate G d) (girth : (↑(2*k+7) : ℕ∞) ≤ G.egirth)
    (size : Fintype.card V ≤ 2^(d^k)) :
    G.Colorable (((192*(2*(k+1))^(k+1)+4)*d) / Nat.log (logBase k) d) := by
  let b := 2*(k+1)
  have hb : 0 < b := by unfold b; omega
  have one : 1 < logBase k := by
    change 1 < 16*b^(k+1)
    have : 0 < b^(k+1) := by positivity
    omega
  have hd : 0 < d := by omega
  let t := Nat.log (logBase k) d
  have ht : 0 < t := Nat.log_pos one big
  obtain ⟨good, power⟩ := scale (k := k) (b := b) ht (Nat.pow_log_le_self (logBase k) hd.ne')
  let m := d/(b^t*t)+1
  have large : 4*2^t ≤ m :=
    ((Nat.le_div_iff_mul_le (by positivity : 0 < b^t*t)).mpr good).trans (Nat.le_succ _)
  have hm : 0 < m := Nat.succ_pos _
  have low := (Nat.le_mul_of_pos_left (b^t*t) (by positivity : 0 < 4*2^t)).trans good
  obtain ⟨bound, cap⟩ : d ≤ m*(b^t*t) ∧ m*(b^t*t) ≤ 2*d := roundUp (by positivity) low
  rw [mul_left_comm, ← mul_assoc] at bound cap
  have small : d^k ≤ (b*m*t)^(k+1) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← pow_succ']
    calc
      _ ≤ (b^t*m*t)^(k+1) := Nat.pow_le_pow_left bound _
      _ = (b^t)^(k+1)*(m*t)^(k+1) := by rw [mul_assoc, mul_pow]
      _ ≤ _ := Nat.mul_le_mul power
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left m hb)) _)
  rw [show 2*k+7 = 2*(k+1)+5 by omega] at girth
  apply (deg.mono bound).ordered girth
  intro A tree limit
  have col := OrderData.iterate tree le_rfl hb ht large
    (size.trans (Nat.pow_le_pow_right (by decide) small)) limit
  exact col.mono (Subset.refl _) ((Nat.le_div_iff_mul_le ht).mpr
    (residual_cost (k := k) rfl (by positivity) cap))

end TruthMines.HighGirthDegeneracy
