module

public import TruthMines.Results.AffineTriples.Halves
public import TruthMines.Results.AffineTriples.LocalLoss

/-! # Stability of the endpoint congruence bound -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem outer_chain {X V : ISet} (Y : ISet) (d : ℤ) (hx : X.Nonempty) (hv : V.Nonempty) :
    hits X Y V d ≤ wt Y + (wt X-1)*(wt V-1) := by
  simpa using chain_bound X Y V d 1 (card_pos.mpr hx) (card_pos.mpr hv)

/-- A multiplicity version of the sumset estimate |2X+X| ≥ 3|X|−2.
Remove a single boundary chain for each parity of the last endpoint. -/
theorem doubling_loss (X Y : ISet) : 3*wt X - 2 - wt Y ≤ wt X^2 - hits X Y X 0 := by
  induction X using WellFounded.induction (measure diam).wf generalizing Y with
  | h X ih =>
    rcases lt_or_ge 1 X.card with hx | hx
    · obtain ⟨p,q,hop,hpq⟩ := order_halves X
      rcases (slice X 2 p).eq_empty_or_nonempty with h | h
      · have ho := single_half hop h
        obtain ⟨_,hd⟩ := half_descent ho hx
        have hh := ih (lowerSet X 2 q) hd (lowerSet Y 2 q)
        rw [wt_lower X (by decide : (2:ℤ) ≠ 0),wt_lower Y (by decide : (2:ℤ) ≠ 0),ho,
          ← all_one_half Y ho (d := 0) (by decide)] at hh
        linarith only [hh,(parities Y hop).weight,wt_nonneg (slice Y 2 p)]
      · have hq : (slice X 2 q).Nonempty := by
          have hg : 0 < wt (slice X 2 q) := zero_lt_one.trans_le ((wt_pos h).trans hpq)
          unfold wt at hg
          exact card_pos.mp (by exact_mod_cast hg)
        have hn := card_pos.mp (by omega : 0 < X.card)
        have hp₁ := outer_chain (slice Y 2 p) 0 hn h
        have hp₂ := outer_chain (slice Y 2 q) 0 hn hq
        have ex := (parities X hop).weight
        rw [both_parts X Y X hop (by decide),ex,(parities Y hop).weight]
        rw [ex] at hp₁ hp₂
        linarith only [hp₁,hp₂]
    · have h := cap_first X Y X 0
      rcases Nat.eq_zero_or_pos X.card with h0 | h0
      · rw [card_eq_zero.mp h0] at h ⊢
        rw [wt_empty] at h ⊢
        linarith only [h,wt_nonneg Y]
      · have e : wt X = 1 := by unfold wt; exact_mod_cast (show X.card = 1 by omega)
        rw [e] at h ⊢
        linarith only [h]

private theorem class_size (X : ISet) (i : Fin 3) :
    3*bins X 1 i ≤ wt X + missing X + 2 := by
  have h := loss_one X X (Or.inl rfl) i
  rw [loss] at h
  have g := doubling_loss (slice X 3 (residue 1 i)) X
  rw [← bins_at] at g
  unfold missing
  linarith only [g,h]

private theorem imbalance {a b c W m : ℝ} (h : a+b+c = W)
    (ha : 3*a ≤ W+m) (hb : 3*b ≤ W+m) (hc : 3*c ≤ W+m) :
    3*(a*a + b*b + c*c) - W^2 ≤ 3*m^2 := by
  subst W
  have hl : -m ≤ a-b := by linarith only [hb,hc]
  have hr : a-b ≤ m := by linarith only [ha,hc]
  have h₀ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have h₁ := mul_nonneg (sub_nonneg.mpr (show -m ≤ b-c by linarith only [ha,hc]))
    (sub_nonneg.mpr (show b-c ≤ m by linarith only [ha,hb]))
  have h₂ := mul_nonneg (sub_nonneg.mpr (show -m ≤ c-a by linarith only [ha,hb]))
    (sub_nonneg.mpr (show c-a ≤ m by linarith only [hb,hc]))
  linarith only [h₀,h₁,h₂]

/-- Very negative deficits force many missing congruent pairs. -/
theorem defect_stability (X : ISet) : -defect X/2 ≤ 2*(missing X + 2)^2 := by
  have h := imbalance (W := wt X) (m := missing X + 2) (bins_tot X (Or.inl rfl))
    (by linarith only [class_size X 0]) (by linarith only [class_size X 1])
    (by linarith only [class_size X 2])
  have e : hits X X X 0 ≤ pair (bins X 1) (bins X 1) :=
    unshifted_cap X X X (Or.inl rfl)
  unfold pair at e
  unfold defect
  linarith only [h,e,sq_nonneg (missing X + 2)]

end TruthMines.Results.AffineTriples
