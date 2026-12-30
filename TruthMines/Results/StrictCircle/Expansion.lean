module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Derivative
public import TruthMines.Results.StrictCircle.Tuning
public import TruthMines.Results.StrictCircle.Lower
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expansion of the pair count under arbitrary real offsets. When the
ordinary count is very small, the small-set estimate pays the whole
exponential cost. Otherwise most coordinates have low charge and the
derivative grows by induction on the remaining coordinates. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

variable {n k : ℕ} {r c : ℝ} {s t : Finset (Vec (n+1))}

private theorem budget {d : Fin (n+1) → ℝ} {w : ℝ} (p : 0 < joint s t)
    (u : -4000000 * log (joint s t) ≤ ↑(n+1 : ℕ))
    (hw : 0 ≤ w) (hd : ∀ i, 0 ≤ d i)
    (good : ∀ i, 2000000 * charge s t i ≤ joint s t → 2*w ≤ d i) :
    ↑(n+1 : ℕ) * w ≤ ∑ i, d i := by
  have b (i : Fin (n+1)) :
      (joint s t - 2000000 * charge s t i) * (2*w) ≤ joint s t * d i := by
    rcases le_total (2000000 * charge s t i) (joint s t) with h|h
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg (by norm_num)
        (charge_nonneg s t i))) (by positivity)).trans (mul_le_mul_of_nonneg_left (good i h) p.le)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      (mul_nonneg p.le (hd i))
  have a := sum_le_sum (s := univ) (fun i _ => b i)
  rw [← sum_mul,← mul_sum, sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at a
  have v := mul_le_mul_of_nonneg_left u p.le
  have q : 4000000 * ∑ i, charge s t i ≤ joint s t * ↑(n+1 : ℕ) := by
    linarith only [v, charges s t]
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [a,mul_le_mul_of_nonneg_right q hw]

private theorem integrate {f g : ℝ → ℝ} {a : ℝ} {m : ℕ} (h : a ≤ f 0)
    (hd : ∀ z, HasDerivAt f (g z) z)
    (p : ∀ z, 0 ≤ z → z ≤ 1 → ↑(m+1 : ℕ) * (c * (1+c*z)^m * a) ≤ g z)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : (1+c*z)^(m+1)*a ≤ f z := by
  let F (z : ℝ) := f z - (1+c*z)^(m+1)*a
  let G (z : ℝ) := g z - ↑(m+1 : ℕ) * (c * (1+c*z)^m * a)
  have he (w : ℝ) : HasDerivAt F (G w) w := by
    have q := (((hasDerivAt_id' w).const_mul c).const_add 1).pow (m+1)
    convert (hd w).sub (q.mul_const a) using 1
    unfold G
    simp only [Nat.add_sub_cancel]
    ring
  have hmono : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc 0 1)
    · exact fun w _ => (he w).continuousAt.continuousWithinAt
    · exact fun w _ => (he w).hasDerivWithinAt
    · intro w hw
      obtain ⟨hl,hu⟩ := interior_subset hw
      exact sub_nonneg.mpr (p w hl hu)
  have i0 : 0 ≤ F 0 := by simpa [F] using h
  exact sub_nonneg.mp (i0.trans (hmono ⟨le_rfl,zero_le_one⟩ ⟨hz,hz'⟩ hz))

theorem grow (h : Tuning k r c) (s t : Finset (Vec n)) (f g : Scores n) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1+c*z)^n * ratio r s t ^ k ≤ pairsAt s t f g z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,one_mul]
    exact (h.initial s t).trans (ordinary_le s t f g hz)
  | succ n ih =>
    rcases (joint_nonneg s t).eq_or_lt with he|p
    · have h0 := (ratio_nonneg r s t)
      have ht := le_antisymm ((h.initial s t).trans_eq he.symm) (pow_nonneg h0 k)
      rw [ht,mul_zero]
      exact he.le.trans (ordinary_le s t f g hz)
    rcases le_total (↑(n+1 : ℕ) : ℝ) (-4000000 * log (joint s t)) with u|u
    · exact (h.tiny p u hz hz').trans (ordinary_le s t f g hz)
    refine integrate (g := fun w => ∑ i, contribution s t f g w i)
      ((h.initial s t).trans_eq (pairs_zero s t f g).symm) (pair_deriv s t f g) ?_ hz hz'
    intro w hw hw'
    have hc := h.pos
    have q := ratio_nonneg r s t
    have b : 0 ≤ (1+c*w)^n := by positivity
    apply budget p u (by positivity) (fun _ => totalPairs_nonneg (marked_nonneg _ _ _ _ hw _))
    intro i hi
    obtain ⟨a,d,x,y,hx,hr⟩ := witness f g h.exp p hi
    have v := (ih x y (trim f i a) (trim g i d) hw hw').trans (forced_le hw hx)
    have t₁ := pow_le_pow_left₀ (mul_nonneg (bonus_pos h.exp).le q) hr k
    rw [mul_pow] at t₁
    have t₂ := (mul_le_mul_of_nonneg_right h.price (pow_nonneg q k)).trans t₁
    unfold contribution at v
    linarith only [v,mul_le_mul_of_nonneg_left t₂ b]

theorem many_pairs (h : Tuning k r c) (s : Finset (Vec n)) (f : Scores n) :
    (1+c)^n * mass s ^ (4*k) ≤ pairsAt s s f f 1 := by
  have a : mass s ^ 4 ≤ ratio r s s := by
    rcases (mass_nonneg s).eq_or_lt with e|e
    · rw [← e,zero_pow (by decide : 4 ≠ 0)]
      exact ratio_nonneg _ _ _
    have w : pool s s = mass s := by unfold pool; ring
    rw [ratio,w]
    exact (joint_lower s).trans (le_div_self (joint_nonneg _ _) (by positivity)
      (rpow_le_one e.le (mass_le_one s) (by linarith [h.exp])))
  have p := grow h s s f f zero_le_one (le_refl 1)
  rw [mul_one] at p
  rw [pow_mul]
  have hc := h.pos
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a k) (by positivity)).trans p

end TruthMines.Results.StrictCircle
