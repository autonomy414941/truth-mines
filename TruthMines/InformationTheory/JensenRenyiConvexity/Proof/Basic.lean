module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.BigOperators.Field
public import TruthMines.InformationTheory.JensenRenyiConvexity.Statement

/-!
# Basic facts about Rényi power sums

Positivity and the range of the power sum `∑ i, p i ^ α` on probability vectors, the power sums
of uniform distributions and of disjointly supported vectors, the closed form of `J_α` on a point
mass and a disjoint uniform block (equation (1) of the source), and elementary bounds on `L_b(m)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

open Real Finset

/-- At order one the Rényi entropy is the Shannon entropy `-∑ p_i log p_i`. -/
lemma renyiEntropy_one {ι : Type*} [Fintype ι] (p : ι → ℝ) : renyiEntropy 1 p = ∑ i, negMulLog (p i) := by
  simp [renyiEntropy]

variable {ι : Type*} [Fintype ι]

/-! ### Probability vectors -/

lemma ProbVec.le_one {p : ι → ℝ} (hp : p ∈ ProbVec ι) (i : ι) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

lemma ProbVec.exists_pos {p : ι → ℝ} (hp : p ∈ ProbVec ι) : ∃ i, 0 < p i := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  linarith [hp.2]

lemma ProbVec.card_pos {p : ι → ℝ} (hp : p ∈ ProbVec ι) : 0 < (Fintype.card ι : ℝ) := by
  obtain ⟨i, -⟩ := ProbVec.exists_pos hp
  have : Nonempty ι := ⟨i⟩
  exact_mod_cast Fintype.card_pos

lemma convex_probVec : Convex ℝ (ProbVec ι) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hg.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf.2, hg.2]
    linarith

lemma midpoint_mem_probVec {p q : ι → ℝ} (hp : p ∈ ProbVec ι) (hq : q ∈ ProbVec ι) :
    (fun i => (p i + q i) / 2) ∈ ProbVec ι := by
  refine ⟨fun i => by linarith [hp.1 i, hq.1 i], ?_⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hq.2]
  norm_num

/-! ### Power sums -/

lemma powerSum_pos {p : ι → ℝ} (hp : p ∈ ProbVec ι) (α : ℝ) : 0 < ∑ i, p i ^ α := by
  obtain ⟨j, hj⟩ := ProbVec.exists_pos hp
  exact lt_of_lt_of_le (rpow_pos_of_pos hj α)
    (Finset.single_le_sum (fun i _ => rpow_nonneg (hp.1 i) α) (Finset.mem_univ j))

lemma renyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : ι → ℝ) :
    renyiEntropy α p = log (∑ i, p i ^ α) / (1 - α) := by
  simp [renyiEntropy, hα]

lemma jensenRenyi_self (α : ℝ) (p : ι → ℝ) : jensenRenyi α p p = 0 := by
  have : (fun i => (p i + p i) / 2) = p := funext fun i => by ring
  rw [jensenRenyi, this]
  ring

lemma jensenRenyi_comm (α : ℝ) (p q : ι → ℝ) : jensenRenyi α p q = jensenRenyi α q p := by
  unfold jensenRenyi
  simp_rw [add_comm (p _) (q _)]
  ring

/-- For `0 ≤ α ≤ 1` the power sum of a probability vector is at least one. -/
lemma one_le_powerSum {α : ℝ} (hα : α ≤ 1) {p : ι → ℝ} (hp : p ∈ ProbVec ι) :
    1 ≤ ∑ i, p i ^ α := by
  rw [← hp.2]
  exact Finset.sum_le_sum fun i _ => self_le_rpow_of_le_one (hp.1 i) (ProbVec.le_one hp i) hα

/-- For `α ≥ 1` the power sum of a probability vector is at most one. -/
lemma powerSum_le_one {α : ℝ} (hα : 1 ≤ α) {p : ι → ℝ} (hp : p ∈ ProbVec ι) :
    ∑ i, p i ^ α ≤ 1 := by
  rw [← hp.2]
  exact Finset.sum_le_sum fun i _ => rpow_le_self_of_le_one (hp.1 i) (ProbVec.le_one hp i) hα

lemma card_rpow_one_sub (d : ℝ) (hd : 0 < d) (α : ℝ) : d ^ (1 - α) = d * (1 / d) ^ α := by
  rw [rpow_sub hd, rpow_one, one_div, inv_rpow hd.le]
  ring

/-- For `0 ≤ α ≤ 1` the power sum is at most `d ^ (1 - α)`, by Jensen's inequality. -/
lemma powerSum_le_card {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {p : ι → ℝ} (hp : p ∈ ProbVec ι) :
    ∑ i, p i ^ α ≤ (Fintype.card ι : ℝ) ^ (1 - α) := by
  have hd := ProbVec.card_pos hp
  have hJ := (concaveOn_rpow hα0 hα1).le_map_sum (t := Finset.univ)
    (w := fun _ => 1 / (Fintype.card ι : ℝ))
    (p := p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => Set.mem_Ici.mpr (hp.1 i))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, mul_one] at hJ
  rw [card_rpow_one_sub _ hd]
  have := mul_le_mul_of_nonneg_left hJ hd.le
  rwa [← mul_assoc, mul_one_div_cancel hd.ne', one_mul] at this

/-- For `α ≥ 1` the power sum is at least `d ^ (1 - α)`, by Jensen's inequality. -/
lemma card_le_powerSum {α : ℝ} (hα : 1 ≤ α) {p : ι → ℝ} (hp : p ∈ ProbVec ι) :
    (Fintype.card ι : ℝ) ^ (1 - α) ≤ ∑ i, p i ^ α := by
  have hd := ProbVec.card_pos hp
  have hJ := (convexOn_rpow hα).map_sum_le (t := Finset.univ)
    (w := fun _ => 1 / (Fintype.card ι : ℝ))
    (p := p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => Set.mem_Ici.mpr (hp.1 i))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, mul_one] at hJ
  rw [card_rpow_one_sub _ hd]
  have := mul_le_mul_of_nonneg_left hJ hd.le
  rwa [← mul_assoc, mul_one_div_cancel hd.ne', one_mul] at this

/-- Power sums add over disjointly supported vectors. -/
lemma powerSum_add_of_disjoint {α : ℝ} (hα : α ≠ 0) {p q : ι → ℝ}
    (h : ∀ i, p i = 0 ∨ q i = 0) :
    ∑ i, (p i + q i) ^ α = ∑ i, p i ^ α + ∑ i, q i ^ α := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h, zero_rpow hα]

/-- The power sum of a midpoint. -/
lemma powerSum_midpoint (α : ℝ) {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∑ i, ((p i + q i) / 2) ^ α = (∑ i, (p i + q i) ^ α) / 2 ^ α := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_rpow (add_nonneg (hp i) (hq i)) zero_le_two]

/-! ### Uniform distributions -/

section Uniform

variable [DecidableEq ι]

omit [Fintype ι] in
lemma uniformOn_nonneg (S : Finset ι) (i : ι) : 0 ≤ uniformOn S i := by
  unfold uniformOn
  split_ifs <;> positivity

lemma sum_ite_mem_const (S : Finset ι) (c : ℝ) :
    ∑ i, (if i ∈ S then c else 0) = S.card * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma uniformOn_mem {S : Finset ι} (hS : S.Nonempty) : uniformOn S ∈ ProbVec ι := by
  refine ⟨uniformOn_nonneg S, ?_⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  simp only [uniformOn]
  rw [sum_ite_mem_const]
  field_simp

lemma powerSum_uniformOn {α : ℝ} (hα : α ≠ 0) {S : Finset ι} (hS : S.Nonempty) :
    ∑ i, uniformOn S i ^ α = (S.card : ℝ) ^ (1 - α) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have : ∀ i, uniformOn S i ^ α = if i ∈ S then ((S.card : ℝ)⁻¹) ^ α else 0 := by
    intro i
    unfold uniformOn
    split_ifs <;> simp [zero_rpow hα]
  simp_rw [this]
  rw [sum_ite_mem_const, card_rpow_one_sub _ hc, one_div]

lemma renyiEntropy_uniformOn {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {S : Finset ι}
    (hS : S.Nonempty) : renyiEntropy α (uniformOn S) = log S.card := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  rw [renyiEntropy_of_ne_one hα1, powerSum_uniformOn hα0 hS, log_rpow hc]
  field_simp

/-- The key identity behind equation (1): `log (1 + s ^ c) = log 2 + (c/2) log s + log cosh`. -/
lemma log_one_add_rpow {s : ℝ} (hs : 0 < s) (c : ℝ) :
    log (1 + s ^ c) = log 2 + c / 2 * log s + log (cosh (c / 2 * log s)) := by
  set x := c / 2 * log s
  have hsc : s ^ c = exp x * exp x := by
    rw [rpow_def_of_pos hs, ← exp_add]
    congr 1
    simp only [x]
    ring
  have hkey : 1 + s ^ c = 2 * exp x * cosh x := by
    rw [hsc, cosh_eq]
    have : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    linear_combination (-1 : ℝ) * this
  rw [hkey, log_mul (by positivity) (cosh_pos x).ne', log_mul (by norm_num) (exp_pos x).ne',
    log_exp]

/-- Equation (1): `J_α` of a point mass and a uniform distribution on a disjoint block of size
`m` equals `log 2 + (1 - α)⁻¹ log cosh (((1 - α)/2) log m)`. -/
lemma jensenRenyi_point_uniform {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {a : ι} {S : Finset ι}
    (ha : a ∉ S) (hS : S.Nonempty) :
    jensenRenyi α (uniformOn {a}) (uniformOn S) =
      log 2 + log (cosh ((1 - α) / 2 * log S.card)) / (1 - α) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  have hdisj : ∀ i, uniformOn {a} i = 0 ∨ uniformOn S i = 0 := by
    intro i
    by_cases hi : i = a
    · right
      subst hi
      simp [uniformOn, ha]
    · left
      simp [uniformOn, hi]
  have hmid : ∑ i, ((uniformOn {a} i + uniformOn S i) / 2) ^ α =
      (1 + (S.card : ℝ) ^ (1 - α)) / 2 ^ α := by
    rw [powerSum_midpoint α (uniformOn_nonneg _) (uniformOn_nonneg _),
      powerSum_add_of_disjoint hα0.ne' hdisj, powerSum_uniformOn hα0.ne' hS,
      powerSum_uniformOn hα0.ne' (Finset.singleton_nonempty a)]
    simp
  unfold jensenRenyi
  rw [renyiEntropy_uniformOn hα0.ne' hα1 hS,
    renyiEntropy_uniformOn hα0.ne' hα1 (Finset.singleton_nonempty a),
    renyiEntropy_of_ne_one hα1, hmid,
    log_div (by positivity) (by positivity), log_one_add_rpow hc, log_rpow zero_lt_two]
  simp only [Finset.card_singleton, Nat.cast_one, log_one]
  field_simp
  ring

end Uniform

/-! ### The function `L_b(m)` -/

lemma logCoshGap_one (b : ℝ) : logCoshGap b 1 = 0 := by
  simp [logCoshGap]

lemma logCoshGap_neg (b m : ℝ) :
    log (cosh (-b / 2 * log m)) / (-b) = -logCoshGap b m := by
  rw [logCoshGap, neg_div, neg_mul, cosh_neg, div_neg]

lemma logCoshGap_pos {b m : ℝ} (hb : 0 < b) (hm : 1 < m) : 0 < logCoshGap b m := by
  unfold logCoshGap
  have hy : b / 2 * log m ≠ 0 := by
    have := log_pos hm
    positivity
  exact div_pos (log_pos (one_lt_cosh.mpr hy)) hb

lemma logCoshGap_mono {b m m' : ℝ} (hb : 0 < b) (hm : 1 ≤ m) (hmm' : m ≤ m') :
    logCoshGap b m ≤ logCoshGap b m' := by
  unfold logCoshGap
  have hl : 0 ≤ log m := log_nonneg hm
  have hl' : log m ≤ log m' := log_le_log (by linarith) hmm'
  apply div_le_div_of_nonneg_right _ hb.le
  apply log_le_log (cosh_pos _)
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg (by positivity) hl),
    abs_of_nonneg (mul_nonneg (by positivity) (hl.trans hl'))]
  exact mul_le_mul_of_nonneg_left hl' (by positivity)

lemma log_cosh_le_abs (y : ℝ) : log (cosh y) ≤ |y| := by
  rw [← cosh_abs, log_le_iff_le_exp (cosh_pos _), cosh_eq]
  have h1 : exp (-|y|) ≤ exp |y| := exp_le_exp.mpr (by linarith [abs_nonneg y])
  linarith

lemma abs_sub_log_two_le_log_cosh (y : ℝ) : |y| - log 2 ≤ log (cosh y) := by
  rw [← cosh_abs]
  have hle : exp |y| / 2 ≤ cosh |y| := by
    rw [cosh_eq]
    have := exp_pos (-|y|)
    linarith
  have hlog : log (exp |y| / 2) = |y| - log 2 := by
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp]
  rw [← hlog]
  exact log_le_log (by positivity) hle

/-- `½ log m - log 2 / b ≤ L_b(m) ≤ ½ log m` for `m ≥ 1`. -/
lemma logCoshGap_bounds {b m : ℝ} (hb : 0 < b) (hm : 1 ≤ m) :
    log m / 2 - log 2 / b ≤ logCoshGap b m ∧ logCoshGap b m ≤ log m / 2 := by
  have hl : 0 ≤ log m := log_nonneg hm
  have hy : |b / 2 * log m| = b / 2 * log m := abs_of_nonneg (mul_nonneg (by positivity) hl)
  have h1 := log_cosh_le_abs (b / 2 * log m)
  have h2 := abs_sub_log_two_le_log_cosh (b / 2 * log m)
  rw [hy] at h1 h2
  unfold logCoshGap
  constructor
  · rw [le_div_iff₀ hb]
    have : (log m / 2 - log 2 / b) * b = b / 2 * log m - log 2 := by field_simp
    linarith
  · rw [div_le_iff₀ hb]
    linarith

end TruthMines.InformationTheory.JensenRenyiConvexity
