module

public import TruthMines.InformationTheory.JensenRenyiConvexity.Statement
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.Basic
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.JointConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The size of the failure of joint convexity

Theorem 2 of `experiments/jensen-renyi-convexity/README.md` for classical distributions, with
`d = Fintype.card ι ≥ 2` and `L_b = logCoshGap b`:

* for `0 < α < 1`: `L_{1-α}(d - 1) ≤ D_α(d) ≤ log 2 + L_{1-α}(d)` and
  `log 2 + L_{1-α}(d - 1) ≤ M_α(d) ≤ log 2 + L_{1-α}(d)`;
* for `α > 1`: `L_{α-1}(⌊d / 2⌋) ≤ D_α(d) ≤ ½ log d + α log 2 / (α - 1)`;
* consequently `D_α(d) = ½ log d + O_α(1)` for every fixed `α > 0`, `α ≠ 1`.

The upper bounds come from pairwise range bounds on `J_α`; the lower bounds are explicit mixtures
of point masses and uniform distributions, evaluated with equation (1).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

open Real Finset

variable {ι : Type*} [Fintype ι]

/-! ### The range of the Rényi entropy -/

lemma renyiEntropy_nonneg {α : ℝ} (hα1 : α ≠ 1) {p : ι → ℝ}
    (hp : p ∈ ProbVec ι) : 0 ≤ renyiEntropy α p := by
  rw [renyiEntropy_of_ne_one hα1]
  rcases lt_or_gt_of_ne hα1 with h | h
  · exact div_nonneg (log_nonneg (one_le_powerSum h.le hp)) (by linarith)
  · exact div_nonneg_of_nonpos (log_nonpos (powerSum_pos hp α).le (powerSum_le_one h.le hp))
      (by linarith)

lemma renyiEntropy_le_log_card {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {p : ι → ℝ}
    (hp : p ∈ ProbVec ι) : renyiEntropy α p ≤ log (Fintype.card ι) := by
  have hd := ProbVec.card_pos hp
  rw [renyiEntropy_of_ne_one hα1]
  rcases lt_or_gt_of_ne hα1 with h | h
  · have hc : 0 < 1 - α := by linarith
    rw [div_le_iff₀ hc]
    have := log_le_log (powerSum_pos hp α) (powerSum_le_card hα0.le h.le hp)
    rw [log_rpow hd] at this
    linarith
  · have hc : 1 - α < 0 := by linarith
    rw [div_le_iff_of_neg hc]
    have := log_le_log (by positivity) (card_le_powerSum h.le hp)
    rw [log_rpow hd] at this
    linarith

/-! ### Pairwise bounds on `J_α` -/

/-- `log (e^x + e^y) = log 2 + (x + y) / 2 + log cosh ((x - y) / 2)`. -/
lemma log_exp_add_exp (x y : ℝ) :
    log (exp x + exp y) = log 2 + (x + y) / 2 + log (cosh ((x - y) / 2)) := by
  have h1 : exp ((x + y) / 2) * exp ((x - y) / 2) = exp x := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : exp ((x + y) / 2) * exp (-((x - y) / 2)) = exp y := by
    rw [← exp_add]
    congr 1
    ring
  have h : exp x + exp y = 2 * exp ((x + y) / 2) * cosh ((x - y) / 2) := by
    rw [cosh_eq]
    linear_combination -h1 - h2
  rw [h, log_mul (by positivity) (cosh_pos _).ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]

section BelowOne

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
include hα0 hα1

/-- Below order one, `J_α ≥ 0` (concavity of `H_α`). -/
lemma jensenRenyi_nonneg_of_lt_one {p q : ι → ℝ} (hp : p ∈ ProbVec ι) (hq : q ∈ ProbVec ι) :
    0 ≤ jensenRenyi α p q := by
  have hc : 0 < 1 - α := by linarith
  have hu := powerSum_pos hp α
  have hv := powerSum_pos hq α
  have hs : (∑ i, p i ^ α + ∑ i, q i ^ α) / 2 ≤ ∑ i, ((p i + q i) / 2) ^ α := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (concaveOn_rpow hα0.le hα1.le).2 (Set.mem_Ici.mpr (hp.1 i))
      (Set.mem_Ici.mpr (hq.1 i)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (p i + q i) / 2 = 1 / 2 * p i + 1 / 2 * q i by ring]
    linarith
  have h1 := log_le_log (by positivity) hs
  have h2 : (log (∑ i, p i ^ α) + log (∑ i, q i ^ α)) / 2 ≤
      log ((∑ i, p i ^ α + ∑ i, q i ^ α) / 2) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hv)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (∑ i, p i ^ α + ∑ i, q i ^ α) / 2 =
      1 / 2 * ∑ i, p i ^ α + 1 / 2 * ∑ i, q i ^ α by ring]
    linarith
  rw [jensenRenyi, renyiEntropy_of_ne_one hα1.ne, renyiEntropy_of_ne_one hα1.ne,
    renyiEntropy_of_ne_one hα1.ne]
  have e : ∀ A B C : ℝ, A / (1 - α) - (B / (1 - α) + C / (1 - α)) / 2 =
      (A - (B + C) / 2) / (1 - α) := fun A B C => by ring
  rw [e]
  exact div_nonneg (by linarith) hc.le

/-- Below order one, `J_α ≤ log 2 + L_{1-α}(d)`. -/
lemma jensenRenyi_le_of_lt_one {p q : ι → ℝ} (hp : p ∈ ProbVec ι) (hq : q ∈ ProbVec ι) :
    jensenRenyi α p q ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι) := by
  have hc : 0 < 1 - α := by linarith
  have hd := ProbVec.card_pos hp
  have hu := powerSum_pos hp α
  have hv := powerSum_pos hq α
  rw [jensenRenyi, renyiEntropy_of_ne_one hα1.ne, renyiEntropy_of_ne_one hα1.ne,
    renyiEntropy_of_ne_one hα1.ne, logCoshGap]
  set u := ∑ i, p i ^ α
  set v := ∑ i, q i ^ α
  set s := ∑ i, ((p i + q i) / 2) ^ α
  have hs0 : 0 < s := powerSum_pos (midpoint_mem_probVec hp hq) α
  have hs : s ≤ (u + v) / 2 ^ α := by
    simp only [s, powerSum_midpoint α hp.1 hq.1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => rpow_add_le_add_rpow (hp.1 i) (hq.1 i) hα0.le hα1.le
  have hlog : log s ≤ log 2 + (log u + log v) / 2 + log (cosh ((log u - log v) / 2)) -
      α * log 2 := by
    have := log_le_log hs0 hs
    rw [log_div (by positivity) (by positivity), log_rpow two_pos] at this
    have e := log_exp_add_exp (log u) (log v)
    rw [exp_log hu, exp_log hv] at e
    linarith
  -- the range `0 ≤ log u, log v ≤ (1 - α) log d`
  have hx0 : 0 ≤ log u := log_nonneg (one_le_powerSum hα1.le hp)
  have hy0 : 0 ≤ log v := log_nonneg (one_le_powerSum hα1.le hq)
  have hx1 : log u ≤ (1 - α) * log (Fintype.card ι) := by
    rw [← log_rpow hd]
    exact log_le_log hu (powerSum_le_card hα0.le hα1.le hp)
  have hy1 : log v ≤ (1 - α) * log (Fintype.card ι) := by
    rw [← log_rpow hd]
    exact log_le_log hv (powerSum_le_card hα0.le hα1.le hq)
  have hcosh : log (cosh ((log u - log v) / 2)) ≤
      log (cosh ((1 - α) / 2 * log (Fintype.card ι))) := by
    refine log_le_log (cosh_pos _) (cosh_le_cosh.mpr ?_)
    rw [abs_le]
    have hL : 0 ≤ (1 - α) / 2 * log (Fintype.card ι) := by
      have : 0 ≤ (1 - α) * log (Fintype.card ι) := hx0.trans hx1
      linarith
    rw [abs_of_nonneg hL]
    constructor <;> linarith
  have e : log s / (1 - α) - (log u / (1 - α) + log v / (1 - α)) / 2 =
      (log s - (log u + log v) / 2) / (1 - α) := by ring
  rw [e, div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  linarith

end BelowOne

section AboveOne

variable {α : ℝ} (hα1 : 1 < α)
include hα1

/-- Above order one, `J_α ≥ -½ log d`. -/
lemma neg_half_log_card_le_jensenRenyi {p q : ι → ℝ} (hp : p ∈ ProbVec ι)
    (hq : q ∈ ProbVec ι) : -(log (Fintype.card ι) / 2) ≤ jensenRenyi α p q := by
  have hα0 : 0 < α := by linarith
  have hc : 1 - α < 0 := by linarith
  have hu := powerSum_pos hp α
  have hv := powerSum_pos hq α
  have hs0 := powerSum_pos (midpoint_mem_probVec hp hq) α
  have hs : ∑ i, ((p i + q i) / 2) ^ α ≤ (∑ i, p i ^ α + ∑ i, q i ^ α) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (convexOn_rpow hα1.le).2 (Set.mem_Ici.mpr (hp.1 i))
      (Set.mem_Ici.mpr (hq.1 i)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (p i + q i) / 2 = 1 / 2 * p i + 1 / 2 * q i by ring]
    linarith
  have hHp0 := renyiEntropy_nonneg hα1.ne' hp
  have hHq0 := renyiEntropy_nonneg hα1.ne' hq
  have hHp1 := renyiEntropy_le_log_card hα0 hα1.ne' hp
  have hHq1 := renyiEntropy_le_log_card hα0 hα1.ne' hq
  rw [jensenRenyi]
  simp only [renyiEntropy_of_ne_one hα1.ne'] at hHp0 hHq0 hHp1 hHq1 ⊢
  -- the midpoint entropy is at least the smaller input entropy
  rcases le_total (∑ i, q i ^ α) (∑ i, p i ^ α) with huv | huv
  · have : log (∑ i, ((p i + q i) / 2) ^ α) ≤ log (∑ i, p i ^ α) :=
      log_le_log hs0 (hs.trans (by linarith))
    have : log (∑ i, p i ^ α) / (1 - α) ≤ log (∑ i, ((p i + q i) / 2) ^ α) / (1 - α) :=
      div_le_div_of_nonpos_of_le hc.le this
    linarith
  · have : log (∑ i, ((p i + q i) / 2) ^ α) ≤ log (∑ i, q i ^ α) :=
      log_le_log hs0 (hs.trans (by linarith))
    have : log (∑ i, q i ^ α) / (1 - α) ≤ log (∑ i, ((p i + q i) / 2) ^ α) / (1 - α) :=
      div_le_div_of_nonpos_of_le hc.le this
    linarith

/-- Above order one, `J_α ≤ α log 2 / (α - 1)`. -/
lemma jensenRenyi_le_of_one_lt {p q : ι → ℝ} (hp : p ∈ ProbVec ι) (hq : q ∈ ProbVec ι) :
    jensenRenyi α p q ≤ α * log 2 / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hc : 1 - α < 0 := by linarith
  have hc' : α - 1 ≠ 0 := (by linarith : (0 : ℝ) < α - 1).ne'
  have hu := powerSum_pos hp α
  have hv := powerSum_pos hq α
  have hmid := powerSum_midpoint α hp.1 hq.1
  -- the midpoint power sum is at least `2^(-α)` times each input power sum
  have hlow : ∀ {r : ι → ℝ}, (r = p ∨ r = q) →
      log (∑ i, r i ^ α) - α * log 2 ≤ log (∑ i, ((p i + q i) / 2) ^ α) := by
    intro r hr
    have hr0 : 0 < ∑ i, r i ^ α := by
      rcases hr with rfl | rfl <;> assumption
    have hle : ∑ i, r i ^ α ≤ ∑ i, (p i + q i) ^ α := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hr with rfl | rfl
      · exact rpow_le_rpow (hp.1 i) (by linarith [hq.1 i]) hα0.le
      · exact rpow_le_rpow (hq.1 i) (by linarith [hp.1 i]) hα0.le
    rw [hmid, log_div (hr0.trans_le hle).ne' (by positivity), log_rpow two_pos]
    linarith [log_le_log hr0 hle]
  have h1 := hlow (Or.inl rfl)
  have h2 := hlow (Or.inr rfl)
  rw [jensenRenyi, renyiEntropy_of_ne_one hα1.ne', renyiEntropy_of_ne_one hα1.ne',
    renyiEntropy_of_ne_one hα1.ne']
  set x := log (∑ i, p i ^ α)
  set y := log (∑ i, q i ^ α)
  set z := log (∑ i, ((p i + q i) / 2) ^ α)
  have e : z / (1 - α) - (x / (1 - α) + y / (1 - α)) / 2 = (z - (x + y) / 2) / (1 - α) := by
    ring
  have e2 : α * log 2 / (α - 1) * (1 - α) = -(α * log 2) := by
    rw [show (1 - α) = -(α - 1) by ring, mul_neg, div_mul_cancel₀ _ hc']
  rw [e, div_le_iff_of_neg hc, e2]
  rcases le_total x y with h | h <;> linarith

end AboveOne

end TruthMines.InformationTheory.JensenRenyiConvexity
