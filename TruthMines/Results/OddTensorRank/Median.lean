module

public import TruthMines.Results.OddTensorRank.Ellipse
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# An odd number of sites

Order the closest points on the diameter and take their median. Move it away
from either endpoint by at most four times the square root of the diameter
deficit. This permits charging the two halves of the list to opposite
endpoints, with a square-root loss on just the middle site.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.OddTensorRank

private theorem close_to_min {D t c : ℝ} {r : ℝ → ℝ} (p : Profile D r) (hd : D ≤ 1)
    (hc : c ∈ Icc 0 D) (hm : IsMinOn r (Icc 0 D) c)
    (ht : |t - c| ≤ 4 * √(1 - D)) : r t ≤ 6 * √(1 - D) := by
  have h := p.lip.dist_le_mul t c
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  linarith [p.minimum hd hc hm, le_abs_self (r t - r c)]

private theorem split_sum {S : Type*} [Fintype S] {m : ℕ} (hcard : Fintype.card S = 2 * m + 1)
    (c : S → ℝ) :
    ∃ k : S, ∀ (f : S → ℝ) (L R : ℝ), (∀ i, c i ≤ c k → f i ≤ L) →
      (∀ i, c k ≤ c i → f i ≤ R) → ∑ i, f i ≤ m * (L + R) + f k := by
  let e := (Fintype.equivFinOfCardEq (α := S)
    (show Fintype.card S = m + (m + 1) by omega)).symm
  let σ := (Tuple.sort (c ∘ e)).trans e
  have h : Monotone (c ∘ σ) := Tuple.monotone_sort (c ∘ e)
  refine ⟨σ (Fin.natAdd m 0), fun f L R hl hr => ?_⟩
  have hL : ∀ i : Fin m, f (σ (Fin.castAdd (m + 1) i)) ≤ L :=
    fun i => hl _ (h (show Fin.castAdd (m + 1) i ≤ Fin.natAdd m (0 : Fin (m + 1))
      from Fin.le_def.mpr (by simp)))
  have hR : ∀ i : Fin m, f (σ (Fin.natAdd m i.succ)) ≤ R :=
    fun i => hr _ (h (show Fin.natAdd m (0 : Fin (m + 1)) ≤ Fin.natAdd m i.succ
      from Fin.le_def.mpr (by simp)))
  rw [← σ.sum_comp f, Fin.sum_univ_add, Fin.sum_univ_succ]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hL i)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hR i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
  linarith

theorem median_bound {S : Type*} [Fintype S] {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card S = 2 * m + 1) {D : ℝ} (hd : D ∈ Icc (1 - 1 / 121) 1)
    {r : S → ℝ → ℝ} (p : ∀ i, Profile D (r i)) :
    ∃ t ∈ Icc 0 D, ∑ i, r i t ≤ (m : ℝ) + 27 / m := by
  have hD : 0 ≤ D := by linarith [hd.1]
  choose c hc hmin using fun i => isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hD)
    (p i).lip.continuous.continuousOn
  obtain ⟨k, split⟩ := split_sum hcard c
  let w := √(1 - D)
  have hw : w ^ 2 = 1 - D := Real.sq_sqrt (sub_nonneg.mpr hd.2)
  have hw' : 0 ≤ w := Real.sqrt_nonneg _
  have small : w ≤ 1 / 11 := le_of_sq_le_sq (by linarith [hd.1]) (by norm_num)
  let t := max (4 * w) (min (c k) (D - 4 * w))
  have hL : 4 * w ≤ t := le_max_left _ _
  have hR : t ≤ D - 4 * w := max_le (by linarith [hd.1]) (min_le_right _ _)
  have ht : t ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  have h₁ : ∀ i, c i ≤ c k → r i t ≤ t + (1 - D) / 3 := by
    intro i hi
    rcases le_or_gt (c i) t with hit | hti
    · exact (p i).right_cost hd (hc i) (hmin i) hit ht.2 hL
    have hs : D - 4 * w ≤ t :=
      (min_le_iff.mp (show min (c k) (D - 4 * w) ≤ t from le_max_right _ _)).resolve_left
        (not_le.mpr (hti.trans_le hi))
    have h := close_to_min (p i) hd.2 (hc i) (hmin i) (t := t)
      (abs_le.mpr ⟨by linarith [(hc i).2], by linarith⟩)
    change r i t ≤ 6 * w at h
    linarith [hd.1]
  have h₂ : ∀ i, c k ≤ c i → r i t ≤ D - t + (1 - D) / 3 := by
    intro i hi
    rcases le_or_gt t (c i) with hti | hit
    · exact (p i).left_cost hd (hc i) (hmin i) hti ht.1 (by change 4 * w ≤ _; linarith)
    have hs : t ≤ 4 * w := by
      exact le_of_not_gt fun h => (max_lt_iff.mpr ⟨h, (min_le_left _ _).trans_lt
        (hi.trans_lt hit)⟩ : t < t).false
    have h := close_to_min (p i) hd.2 (hc i) (hmin i) (t := t)
      (abs_le.mpr ⟨by linarith, by linarith [(hc i).1]⟩)
    change r i t ≤ 6 * w at h
    linarith [hd.1]
  have mid : r k t ≤ 6 * w := by
    apply close_to_min (p k) hd.2 (hc k) (hmin k)
    rw [abs_le]
    constructor
    · have h : c k - 4 * w ≤ t := le_trans
        (le_min (by linarith) (by linarith [(hc k).2])) (le_max_right _ _)
      linarith
    · have h : t ≤ 4 * w + c k :=
        max_le (by linarith [(hc k).1]) ((min_le_left _ _).trans (by linarith))
      linarith
  refine ⟨t, ht, (split (fun i => r i t) _ _ h₁ h₂).trans ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have last : 6 * w - m * (1 - D) / 3 ≤ 27 / m := by
    rw [le_div_iff₀ hm', ← hw]
    nlinarith [sq_nonneg ((m : ℝ) * w - 9)]
  linarith

end TruthMines.OddTensorRank
