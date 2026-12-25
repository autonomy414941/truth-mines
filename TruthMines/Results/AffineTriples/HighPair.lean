/-
Adapted from Green24/SharpHighPair.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.AffineTriples.HighDefs

/-!
# Reducing two varying entries to the boundary

Vary entries `0` and `1` by the same increment `h`. The four varying kernels
contribute a total quadratic loss of `3*h^2` to the mixed score, exactly
canceled by the quadratic in the gap. We use the resulting convexity in
supporting-line form, so that zero-length intervals need no special case.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.Hi

noncomputable section

private theorem hinge_support (x y : ℝ) :
    (max x 0)^2 + 2 * max x 0 * (y-x) ≤ (max y 0)^2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    linear_combination sq_nonneg (max y 0)
  · rw [max_eq_left hx]
    linear_combination sq_nonneg (max y 0 - x) +
      2 * mul_le_mul_of_nonneg_left (le_max_left y 0) hx

private theorem phi_support (x y z : ℝ) :
    ∃ m : ℝ, ∀ h : ℝ, phi x y z + m*h - h^2/4 ≤ phi (x+h) y z := by
  refine ⟨(y + z - x + max (x-y-z) 0 - max (y-x-z) 0 - max (z-x-y) 0) / 2, ?_⟩
  intro h
  unfold phi
  linear_combination
    (hinge_support (x-y-z) (x+h-y-z) + hinge_support (y-x-z) (y-(x+h)-z) +
      hinge_support (z-x-y) (z-(x+h)-y)) / 4

private def movePair (a : Tri) (h : ℝ) : Tri := ![a 0 + h, a 1 + h, a 2]

private theorem movePair_zero (a : Tri) (h : ℝ) : movePair a h 0 = a 0 + h := rfl
private theorem movePair_one (a : Tri) (h : ℝ) : movePair a h 1 = a 1 + h := rfl
private theorem movePair_two (a : Tri) (h : ℝ) : movePair a h 2 = a 2 := rfl

private theorem tot_movePair (a : Tri) (h : ℝ) : tot (movePair a h) = tot a + 2*h := by
  simp only [tot, movePair_zero, movePair_one, movePair_two]
  ring

private theorem gap_movePair (a b : Tri) (y h : ℝ) :
    gap (movePair a h) b (tot (movePair a h)) y =
      gap a b (tot a) y + (2*y - 3*(b 0 + b 1)/2 - 3*tot a)*h - 3*h^2 := by
  rw [tot_movePair]
  simp only [gap, pair, movePair_zero, movePair_one, movePair_two]
  ring

private theorem score_support (a b c d : Tri) (y v w : ℝ) :
    ∃ m : ℝ, ∀ h : ℝ, score a b c d y v w + m*h ≤ score (movePair a h) b c d y v w := by
  obtain ⟨p, hp⟩ := phi_support (a 0) v (d 1)
  obtain ⟨q, hq⟩ := phi_support (a 0) w (c 1)
  obtain ⟨r, hr⟩ := phi_support (a 1) v (d 2)
  obtain ⟨s, hs⟩ := phi_support (a 1) w (c 2)
  refine ⟨3*(p+q+r+s) - 4*(v+w) + (v+w)/500000 - (2*y - 3*(b 0 + b 1)/2 - 3*tot a), ?_⟩
  intro h
  unfold score
  rw [gap_movePair, tot_movePair]
  simp only [mix, movePair_zero, movePair_one, movePair_two]
  linear_combination 3 * (hp h + hq h + hr h + hs h)

/-- Replace an endpoint with negative gap by a zero of the gap on its side of `0`.
Only the two resulting endpoints need to belong to the domain. -/
private theorem bracket_bound {f g : ℝ → ℝ} {L U m t M : ℝ}
    (hL : L ≤ 0) (hU : 0 ≤ U) (hc : Continuous g) (hg : 0 ≤ g 0)
    (hs : ∀ h, t + m*h ≤ f h)
    (he : ∀ h, L ≤ h → h ≤ U → 0 ≤ g h → (h = L ∨ h = U ∨ g h = 0) → f h ≤ M) :
    t ≤ M := by
  obtain ⟨l, hl, fl⟩ : ∃ l : ℝ, l ≤ 0 ∧ f l ≤ M := by
    rcases le_total 0 (g L) with h | h
    · exact ⟨L, hL, he L le_rfl (hL.trans hU) h (Or.inl rfl)⟩
    obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc hL hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g L) (g 0) from ⟨h, hg⟩)
    exact ⟨x, hx.2, he x hx.1 (hx.2.trans hU) hxg.ge (Or.inr (Or.inr hxg))⟩
  obtain ⟨r, hr, fr⟩ : ∃ r : ℝ, 0 ≤ r ∧ f r ≤ M := by
    rcases le_total 0 (g U) with h | h
    · exact ⟨U, hU, he U (hL.trans hU) le_rfl h (Or.inr (Or.inl rfl))⟩
    obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc' hU hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g U) (g 0) from ⟨h, hg⟩)
    exact ⟨x, hx.1, he x (hL.trans hx.1) hx.2 hxg.ge (Or.inr (Or.inr hxg))⟩
  rcases le_total m 0 with hm | hm
  · exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hm hl)).trans
      ((hs l).trans fl)
  · exact (le_add_of_nonneg_right (mul_nonneg hm hr)).trans ((hs r).trans fr)

/-- Push the first two entries together until the gap vanishes, the total
mass reaches the cutoff, or one of those two entries vanishes. -/
theorem pairStep : PairStep := by
  intro a b c d y v w _hData hEdge ha hPrev
  let L := -min (a 0) (a 1)
  let U := (y / 2 - tot a) / 2
  let g := fun h : ℝ => gap (movePair a h) b (tot (movePair a h)) y
  have hL : L ≤ 0 := neg_nonpos.mpr (le_min (ha.ha 0) (ha.ha 1))
  have hU : 0 ≤ U := div_nonneg (sub_nonneg.mpr ha.ht) (by norm_num)
  have hc : Continuous g := by
    simp only [g, gap_movePair]
    fun_prop
  have hg : 0 ≤ g 0 := by simpa [g, gap_movePair] using ha.hg
  obtain ⟨m, hs⟩ := score_support a b c d y v w
  refine bracket_bound (f := fun h => score (movePair a h) b c d y v w) hL hU hc hg hs ?_
  intro h hl hu hgap he
  have inside : Inside (movePair a h) b y := by
    refine ⟨?_, ?_, hgap⟩
    · dsimp only [L] at hl
      intro i
      fin_cases i
      · change 0 ≤ a 0 + h
        linarith only [hl, min_le_left (a 0) (a 1)]
      · change 0 ≤ a 1 + h
        linarith only [hl, min_le_right (a 0) (a 1)]
      · exact ha.ha 2
    · rw [tot_movePair]
      dsimp only [U] at hu
      linarith only [hu]
  rcases he with hleft | hright | hzero
  · apply hPrev inside rfl
    change a 0 + h = 0 ∨ a 1 + h = 0
    rw [hleft]
    dsimp only [L]
    rcases le_total (a 0) (a 1) with h01 | h10
    · left
      rw [min_eq_left h01, add_neg_cancel]
    · right
      rw [min_eq_right h10, add_neg_cancel]
  · apply hEdge inside
    left
    rw [tot_movePair, hright]
    dsimp only [U]
    ring
  · exact hEdge inside (Or.inr hzero)

end

end TruthMines.Results.AffineTriples.Hi
