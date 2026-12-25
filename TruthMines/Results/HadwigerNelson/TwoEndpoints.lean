module

public import TruthMines.Results.HadwigerNelson.RowCost
public import TruthMines.Results.HadwigerNelson.ChargeTree

/-!
# Combining the counts at the two endpoints

Use the same placement for both charges. The count with multiplicity
in the transferred part of the angular sweep cancels its counterpart in
the anchor estimate. The excess at the anchor can thus pay for losses
in the sweep, even when the stars have very unevenly spaced directions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.Results.HadwigerNelson

theorem six_of_both {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {C : ℝ} (W : Wave) (hC : 0 ≤ C)
    (hs : ∀ S : Finset ℝ, 2 * W.sector S + W.anchor S - 2*S.card*W.principal ≤ 2*S.card*C)
    (hsize : 8 * E.card * C < π * W.w) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  by_contra hn
  let observed (p : Plane) (θ u y : ℝ) :=
    W.seen (star E p) (u + horizontal p θ) (y + vertical p θ) θ
  have hm (p : Plane) : Measurable fun z : ℝ × ℝ × ℝ => observed p z.1 z.2.1 z.2.2 := by
    unfold observed horizontal vertical
    fun_prop
  have hf := mass_cover (endpoints E) W.pos observed hm (W.cover hE hn)
  have hd : (∑ p ∈ endpoints E, ((star E p).card : ℝ)) ≤ 2 * E.card := by
    exact_mod_cast total_directions E
  refine (not_le_of_gt hsize) (hf.trans ?_)
  calc
    _ ≤ ∑ p ∈ endpoints E, (star E p).card * (4 * C) := by
      apply Finset.sum_le_sum
      intro p _
      let S := star E p
      have h' := hs (reflected S)
      have hr := W.overall (reflected S)
      rw [card_reflected] at h' hr
      rw [show reflected (reflected S) = S by ext; simp [reflected]] at hr
      refine (W.seen_mass S (horizontal p) (vertical p)).trans ?_
      change _ ≤ (S.card : ℝ) * _
      linarith [hs S, W.overall S]
    _ ≤ 8 * E.card * C := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hd hC]

open Grid

theorem six_with_credit {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {W : Wave} {C : ℝ} {D F A : List ArcWeight}
    (hc : ∀ S : Finset ℝ, W.sector S ≤ S.card * C + ArcWeight.value (overlap S) D -
      ArcWeight.value (overlap S) F)
    (ha : ∀ S : Finset ℝ, W.anchor S ≤ 2 * (S.card * W.principal - ArcWeight.value (overlap S) A))
    (hd : ArcWeight.balanced D (F ++ A) = true)
    (hn : 0 ≤ C) (hsize : 8 * E.card * C < π * W.w) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  refine six_of_both hE W hn ?_ hsize
  intro S
  have he := ArcWeight.covers_sound (ArcWeight.covers_of_balanced hd) S
  rw [ArcWeight.value_append] at he
  linarith [hc S, ha S]

end TruthMines.Results.HadwigerNelson
