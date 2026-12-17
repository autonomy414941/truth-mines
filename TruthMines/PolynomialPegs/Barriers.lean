module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

/-- A strict subsolution cannot exceed a supersolution inside an interval. -/
theorem compare {p q A B l r c : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1) (hlr : l ≤ r) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (left : ∀ t, l - A ≤ t → t ≤ l → f t ≤ g t)
    (right : ∀ t, r ≤ t → t ≤ r + B → f t ≤ g t)
    (mid : ∀ t, l < t → t < r →
      f t - g t < c * (p * (f (t-A) - g (t-A)) + q * (f (t+B) - g (t+B)))) :
    ∀ t, l ≤ t → t ≤ r → f t ≤ g t := by
  obtain ⟨x, ⟨hxl,hxr⟩, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show l - A ≤ r + B by linarith)) (cf.sub cg).continuousOn
  intro t htl htr
  have ht : f t - g t ≤ f x - g x := hx (show t ∈ Icc (l - A) (r+B) from
    ⟨by linarith, by linarith⟩)
  by_cases e : x ≤ l
  · linarith [left x hxl e]
  by_cases d : r ≤ x
  · linarith [right x d hxr]
  have h1 : f (x-A) - g (x-A) ≤ f x - g x :=
    hx (show x-A ∈ Icc (l - A) (r+B) from ⟨by linarith, by linarith⟩)
  have h2 : f (x+B) - g (x+B) ≤ f x - g x :=
    hx (show x+B ∈ Icc (l - A) (r+B) from ⟨by linarith, by linarith⟩)
  have e1 := mul_le_mul_of_nonneg_left h1 hp.le
  have e2 := mul_le_mul_of_nonneg_left h2 hq.le
  have h3 := add_le_add e1 e2
  rw [← add_mul, hs, one_mul] at h3
  by_contra! hbad
  have h4 := mul_le_of_le_one_left (show 0 ≤ f x - g x by linarith) hc'
  exact (mid x (lt_of_not_ge e) (lt_of_not_ge d)).not_ge
    ((mul_le_mul_of_nonneg_left h3 hc.le).trans h4)

def shield (u m h a : ℝ) (t : ℝ) := m * exp (-a * (t - u)) + h

theorem shield_eq {p q : ℝ} (hpq : p + q = 1) (u m h a t A B : ℝ) :
    p * shield u m h a (t-A) + q * shield u m h a (t+B) - shield u m h a t =
      m * exp (-a * (t-u)) * (p * exp (a*A) + q * exp (a*(-B)) - 1) := by
  unfold shield
  rw [show -a * (t-A-u) = -a * (t-u) + a*A by ring, Real.exp_add,
      show -a * (t+B-u) = -a * (t-u) + a*(-B) by ring, Real.exp_add]
  linear_combination h * hpq

theorem shield_le {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (u h : ℝ) :
    Antitone (shield u m h a) := by
  intro x y hxy
  unfold shield
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith)) hm.le) _

theorem drift {p q A B : ℝ} (hs : p + q = 1) (h : p*A < q*B) {l : ℝ} (hl : 0 < l) :
    ∃ a : ℝ, 0 < a ∧ a < l ∧ p * exp (a*A) + q * exp (a*(-B)) < 1 := by
  let f (z : ℝ) := p * exp (z*A) + q * exp (z*(-B))
  have hd : HasDerivAt f (p*A-q*B) 0 := by
    simpa [f, sub_eq_add_neg] using!
      ((((hasDerivAt_id' (0 : ℝ)).mul_const A).exp.const_mul p).add
        (((hasDerivAt_id' (0 : ℝ)).mul_const (-B)).exp.const_mul q))
  obtain ⟨a, h1, h2, h3⟩ := ((hd.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (sub_neg.mpr h))).and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)))).exists
  have ha : 0 < a := h2
  have h0 : f 0 = 1 := by simp [f, hs]
  simp only [zero_add, h0, smul_eq_mul] at h1
  exact ⟨a, ha, h3, sub_neg.mp (neg_of_mul_neg_right h1 (inv_pos.mpr ha).le)⟩

end TruthMines.PolynomialPegs
