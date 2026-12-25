module

public import TruthMines.Results.AffineTriples.Minima
public import TruthMines.Results.AffineTriples.CloseBalance

/-! # Exact rounding when each residue block contains both parities -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem both_of_large (X : ISet) {s p q : ℤ} (hs : Turn s) (hop : Opp p q)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i)
    (hp : 36*wt X ≤ 100*wt (slice X 2 p)) (hq : 36*wt X ≤ 100*wt (slice X 2 q))
    (i : Fin 3) : Both (slice X 3 (residue s i)) := by
  have H (a b : ℤ) (hab : Opp a b) (ha : 36*wt X ≤ 100*wt (slice X 2 a)) :
      (slice (slice X 3 (residue s i)) 2 a).Nonempty := by
    have hh := six_lower X hs hab hw hm ha hu i
    rw [bins_at] at hh
    have hpos : 0 < wt (slice (slice X 2 a) 3 (residue s i)) := by linarith only [hh,hw]
    unfold wt at hpos
    have ne := card_pos.mp (by exact_mod_cast hpos :
      0 < (slice (slice X 2 a) 3 (residue s i)).card)
    obtain ⟨x,hx⟩ := ne
    refine ⟨x,?_⟩
    simp only [mem_slice] at hx ⊢
    tauto
  have h₀ := H p q hop hp
  have h₁ := H q p hop.rev hq
  rcases hop with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h₀,h₁⟩
  · exact ⟨h₁,h₀⟩

private theorem lost_formula (X Y : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s)
    (hz : wt Y ≤ wt X) :
    let A := slice X 3 0
    let B := slice X 3 s
    let C := slice X 3 (3-s)
    extra X Y d = (wt X-wt Y)^2 - 3*missing X/2 -
      3 * (lost A Y B d + lost B Y C d + lost C Y A d) := by
  dsimp only
  rw [extra,budget_small hz,defect,missing_eq X hs,shifted_thirds X Y X hs hd]
  have h := trit_balance (bins X s)
  rw [bins_tot X hs] at h
  simp only [cyc,bins0,bins1,bins2] at h
  unfold lost
  linarith only [h]

private theorem split_sizes (X Y : ISet) :
    wt X ≤ wt Y + 1 ∨ wt X = wt Y + 2 ∨ wt Y + 3 ≤ wt X := by
  have h : X.card ≤ Y.card + 1 ∨ X.card = Y.card + 2 ∨ Y.card + 3 ≤ X.card := by omega
  unfold wt
  exact_mod_cast h

theorem sharp_price {X Y : ISet} {s d : ℤ} (hs : Turn s) (hd : d%3 = s) (he : d%2 = 0)
    (hy : Y.Nonempty) (hz : wt Y ≤ wt X) (hb : ∀ i, Both (slice X 3 (residue s i)))
    (hr : extra X Y d ≤ 9/2 - (wt X-wt Y)^2/8 - 3*missing X/2) :
    extra X Y d ≤ 1 - 3*missing X/2 := by
  let A := slice X 3 0
  let B := slice X 3 s
  let C := slice X 3 (3-s)
  have ha : Both A := hb 0
  have hB : Both B := hb 1
  have hc : Both C := hb 2
  have hw : wt A + wt B + wt C = wt X := bins_tot X hs
  have h := lost_formula X Y hs hd hz
  rcases split_sizes X Y with hl | h₂ | hh
  · have hh' := pow_le_pow_left₀ (sub_nonneg.mpr hz)
      (show wt X-wt Y ≤ 1 by linarith only [hl]) 2
    linarith only [h,hh',lost_nn A Y B d,lost_nn B Y C d,lost_nn C Y A d]
  · have hne : A.min' ha.nonempty ≠ B.min' hB.nonempty := by
      intro eq
      have g := (mem_slice.mp (min'_mem _ ha.nonempty)).2
      have g' := (mem_slice.mp (min'_mem _ hB.nonempty)).2
      unfold Turn at hs
      omega
    have ht := two_gap he ha hB hc hy hne (hw.trans h₂)
    rw [h₂] at h
    linarith only [h,ht]
  · rcases le_total (wt X - wt Y) 6 with hlo | hhi
    · have hprod := mul_nonneg (show 0 ≤ wt X-wt Y-3 by linarith only [hh])
        (sub_nonneg.mpr hlo)
      linarith only [h,hw,hprod,one_chain Y he ha.nonempty hB,
        one_chain Y he hB.nonempty hc,one_chain Y he hc.nonempty ha]
    · linarith only [hr,pow_le_pow_left₀ (by norm_num) hhi 2]

end TruthMines.Results.AffineTriples
