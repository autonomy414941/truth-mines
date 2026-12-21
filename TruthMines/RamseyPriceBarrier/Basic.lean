module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A limit on local pivot prices for diagonal Ramsey numbers

This is a theorem about a proof method for Erdős problem 77. The quantity
bounded below is the base certified by the price criterion. The theorem
does not give a lower bound for Ramsey numbers.
-/

@[expose] public section

open Real Set

namespace TruthMines.RamseyPriceBarrier

/-- Neither colour can be disposed of by using a single neighbourhood.
Here x is the fraction of the first forbidden order, and p the density
of the first colour. Both inequalities compare normalized log bounds
after decrementing one of the forbidden orders by t. -/
def Eligible (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    F x ≤ (1-t) * F ((x-t)/(1-t)) - t * log p ∧
    F x ≤ (1-t) * F (x/(1-t)) - t * log (1-p)

/-- A relaxation of a pivot plan. The row weight is w and the column
weights are u,v. Each column has a linear support for the profile.
The only price test retained is the necessary inequality from assigning
a single random colour with all scores zero. -/
def Offer (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ w u v a b c d : ℝ, 0 < w ∧ 0 ≤ u ∧ 0 ≤ v ∧
    (∀ y ∈ Icc (0 : ℝ) 1, u * F y ≤ a*y + b*(1-y)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, v * F y ≤ d*y + c*(1-y)) ∧
    exp (-(a+u*log p)/w) + exp (-(c+v*log (1-p))/w) ≤ 1 ∧
    x*(a+d) + (1-x)*(b+c) < (w+u+v)*F x

/-- Allow arbitrary continuous profiles and real plans that can vary
with both parameters. The boundary requirement is weaker than binary
entropy near the endpoints. -/
def Cover (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ x ∈ Icc (0 : ℝ) (1/100), (9/2)*x ≤ F x ∧ (9/2)*x ≤ F (1-x)) ∧
  ∀ x ∈ Ioo (1/100 : ℝ) (99/100), ∀ p ∈ Ioo (0 : ℝ) 1, Eligible F x p → Offer F x p

noncomputable def entropy (q : ℝ) : ℝ := -q*log q - (1-q)*log (1-q)

theorem entropy_flip (q : ℝ) : entropy (1-q) = entropy q := by
  unfold entropy
  rw [sub_sub_cancel]
  ring

private theorem weighted_log {q : ℝ} (hq : 0 < q) (a : ℝ) :
    q * (1 - a - log q) ≤ exp (-a) := by
  have h := log_le_sub_one_of_pos (div_pos (exp_pos (-a)) hq)
  rw [Real.log_div (exp_pos _).ne' hq.ne', log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub q (exp (-a) / q), mul_div_cancel₀ _ hq.ne'] at h'
  linarith

/-- An entropy bound for the sum of two exponentials. We use both
directions of the comparison with one. -/
theorem entropy_test {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    1 + entropy q ≤ q*a + (1-q)*b + (exp (-a) + exp (-b)) := by
  unfold entropy
  linarith only [weighted_log hq.1 a, weighted_log (sub_pos.mpr hq.2) b]

theorem choose_density {z a b : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : z*a + (1-z)*b ≤ entropy z) :
    ∃ p ∈ Ioo (0 : ℝ) 1, log p ≤ -a ∧ log (1-p) ≤ -b := by
  have he : 1 ≤ exp (-a) + exp (-b) := by linarith [entropy_test hz a b]
  let d := exp (-a) + exp (-b)
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < exp (-a)/d := div_pos (exp_pos _) hd
  have hq : exp (-a)/d < 1 := (div_lt_one hd).mpr (lt_add_of_pos_right _ (exp_pos _))
  refine ⟨_,⟨hp,hq⟩,(Real.log_le_iff_le_exp hp).mpr ?_,
    (Real.log_le_iff_le_exp (sub_pos.mpr hq)).mpr ?_⟩
  · exact div_le_self (exp_pos _).le he
  · rw [show 1-exp (-a)/d = exp (-b)/d by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hd.ne']]
    exact div_le_self (exp_pos _).le he

private theorem support₁ {F : ℝ → ℝ} {a b u x r p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hr' : r < x) (hu : 0 ≤ u)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, u * F y ≤ a*y + b*(1-y))
    (hf : F x ≤ (1-r) * F ((x-r)/(1-r)) - r * log p) :
    u * F x + r * (a + u*log p) ≤ a*x + b*(1-x) := by
  have h₁ := sub_pos.mpr (hr'.trans hx.2)
  have hy : (x-r)/(1-r) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) h₁.le, (div_le_one h₁).mpr (by linarith [hx.2])⟩
  have H := mul_le_mul_of_nonneg_left (h _ hy) h₁.le
  have E := mul_div_cancel₀ (x-r) h₁.ne'
  linarith only [H, congrArg (fun t => (a-b)*t) E, mul_le_mul_of_nonneg_left hf hu]

private theorem support₂ {F : ℝ → ℝ} {c d v x s p : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs' : s < 1-x) (hv : 0 ≤ v)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, v * F y ≤ d*y + c*(1-y))
    (hf : F x ≤ (1-s) * F (x/(1-s)) - s * log (1-p)) :
    v * F x + s * (c + v*log (1-p)) ≤ d*x + c*(1-x) := by
  have h₁ : 0 < 1-s := by linarith [hx.1]
  have hy : x/(1-s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1.le h₁.le, (div_le_one h₁).mpr (by linarith)⟩
  have H := mul_le_mul_of_nonneg_left (h _ hy) h₁.le
  have E := mul_div_cancel₀ x h₁.ne'
  linarith only [H, congrArg (fun t => (d-c)*t) E, mul_le_mul_of_nonneg_left hf hv]

/-- At these two reductions in the forbidden orders, the local price
and support constraints spend the entire budget. -/
theorem no_offer {F : ℝ → ℝ} {p q x r s : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) x) (hs : s ∈ Ioo (0 : ℝ) (1-x))
    (he : (r+s)*q = r) (hrow : F x ≤ (r+s)*entropy q)
    (hf : F x ≤ (1-r) * F ((x-r)/(1-r)) - r * log p)
    (hg : F x ≤ (1-s) * F (x/(1-s)) - s * log (1-p)) : ¬ Offer F x p := by
  rintro ⟨w,u,v,a,b,c,d,hw,hu,hv,h₁,h₂,ht,hb⟩
  have hh : entropy q ≤ q*((a+u*log p)/w) + (1-q)*((c+v*log (1-p))/w) := by
    simp only [neg_div] at ht
    linarith only [ht, entropy_test hq ((a+u*log p)/w) ((c+v*log (1-p))/w)]
  have hh' : w * F x ≤ r * (a+u*log p) + s * (c+v*log (1-p)) := by
    apply (mul_le_mul_of_nonneg_left (hrow.trans
      (mul_le_mul_of_nonneg_left hh (add_pos hr.1 hs.1).le)) hw.le).trans_eq
    rw [mul_add (r+s), ← mul_assoc (r+s), he, ← mul_assoc (r+s),
      show (r+s)*(1-q) = s by linarith]
    rw [mul_add, mul_left_comm w r, mul_left_comm w s,
      mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne']
  linarith only [hb, hh', support₁ hx hr.2 hu h₁ hf, support₂ hx hs.2 hv h₂ hg]

end TruthMines.RamseyPriceBarrier
