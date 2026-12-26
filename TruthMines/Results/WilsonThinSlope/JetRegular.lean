module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetBounds


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma compact_bounds {s : Set E} {f : E → F} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ s, ‖f x‖ ≤ C) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (f := f) fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hl : LocallyLipschitzOn s f := by
    intro x hx
    obtain ⟨K,t,ht,hK⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hs
  refine ⟨max B (L+1 : ℝ), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun x hx => (hB x hx).trans (le_max_left _ _), fun x hx y hy => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (by linarith)) dist_nonneg)

def Lead (δ : ℝ) (a : Block) := ∀ i, δ ≤ (a i i 0).re

def strength (g : Axis → Jet) := ∑ i, ‖g i 0‖^2

lemma Lead.regular {δ : ℝ} {a : Block} (h : Lead δ a) (hδ : 0 < δ) : Regular a := by
  intro i hi
  have := hδ.trans_le (h i)
  simp [hi] at this

lemma longitudinal_pos {δ : ℝ} {g : Axis → Jet} {a : Block}
    (hδ : 0 < δ) (ha : Lead δ a) (hg : 0 < strength g) :
    0 < (longitudinal g a 0).re := by
  rw [longitudinal_value, Complex.re_sum]
  have hp (i : Axis) : 0 < Complex.normSq (a i i 0) :=
    Complex.normSq_pos.mpr (ha.regular hδ i)
  have hex : ∃ i, 0 < ‖g i 0‖^2 := by
    by_contra! h
    exact (not_le.mpr hg) (Finset.sum_nonpos fun i _ => h i)
  obtain ⟨i,hi⟩ := hex
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hδ.trans_le (ha j)).le) (hp j).le
  · rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos hi (hδ.trans_le (ha i))) (hp i)

lemma longitudinal_ne {δ : ℝ} {g : Axis → Jet} {a : Block}
    (hδ : 0 < δ) (ha : Lead δ a) (hg : 0 < strength g) :
    longitudinal g a 0 ≠ 0 := by
  have := longitudinal_pos hδ ha hg
  intro h
  simp [h] at this

lemma closed_lead (δ : ℝ) : IsClosed {a : Block | Lead δ a} := by
  rw [show {a : Block | Lead δ a} = ⋂ i : Axis, {a : Block | δ ≤ (a i i 0).re}
    by ext; simp [Lead]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

lemma continuous_strength : Continuous strength := by
  unfold strength
  fun_prop

abbrev Parameters := (Axis → Jet) × Block

def good (δ B : ℝ) : Set Parameters :=
  {x | ‖x‖ ≤ B ∧ Lead δ x.2 ∧ δ ≤ strength x.1}

lemma compact_good (δ B : ℝ) : IsCompact (good δ B) := by
  have h : good δ B = closedBall 0 B ∩ ({x : Parameters | Lead δ x.2} ∩
      {x : Parameters | δ ≤ strength x.1}) := by
    ext x
    simp [good, mem_closedBall]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right
    (((closed_lead δ).preimage continuous_snd).inter
      (isClosed_le continuous_const (continuous_strength.comp continuous_fst)))

lemma correction_bounds {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ good δ B, |correction x.1 x.2| ≤ C) ∧
      ∀ x ∈ good δ B, ∀ y ∈ good δ B,
        |correction x.1 x.2 - correction y.1 y.2| ≤ C * ‖x-y‖ := by
  simp only [← Real.norm_eq_abs]
  refine compact_bounds (f := fun x : Parameters => correction x.1 x.2)
    (compact_good δ B) ?_
  intro x hx
  exact correction_contDiff (by fun_prop) (by fun_prop) (hx.2.1.regular hδ)
    (longitudinal_ne hδ hx.2.1 (hδ.trans_le hx.2.2))

end

end TruthMines.Results.WilsonThinSlope
