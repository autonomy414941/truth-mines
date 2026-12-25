module

public import TruthMines.Results.AffineTriples.SharpShift

/-! # Removing half-unit rounding losses in the empty-class case -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem Bill.unit {X Y : ISet} {u : ℝ} (h : Bill X Y u)
    (hx : (10:ℝ)^80 ≤ wt X) (hy : (10:ℝ)^80 ≤ wt Y) : u ≤ 1 := by
  obtain ⟨d,e,hd,he,_,_,rfl⟩ := h
  have hn {A : ISet} (ha : (10:ℝ)^80 ≤ wt A) : A.Nonempty := by
    have h : 0 < wt A := by linarith only [ha]
    unfold wt at h
    exact card_pos.mp (by exact_mod_cast h)
  rcases le_total (wt X) (wt Y) with h | h
  · linarith only [extra_up hd h,missing_nonneg X,(tight_shift Y hy X (hn hx) e he).unit]
  · linarith only [extra_up he h,missing_nonneg Y,(tight_shift X hx Y (hn hy) d hd).unit]

theorem third_bill (X : ISet) (i j : ℤ) (hd : (j-i)%3 ≠ 0) :
    Bill (third X i) (third X j)
      (extra (third X i) (third X j) (j-i) + extra (third X j) (third X i) (i-j)) :=
  ⟨_,_,hd,by omega,(estimates _).2 _ _ hd,(estimates _).2 _ _ (by omega),rfl⟩

private theorem three_large {X : ISet} (h : ∀ i : Fin 3, (10:ℝ)^80 ≤ bins X 1 i) :
    -defect X ≤ 3 := by
  have a : (10:ℝ)^80 ≤ wt (third X 0) := (third_weight X 0).symm ▸ h 0
  have b : (10:ℝ)^80 ≤ wt (third X 1) := (third_weight X 1).symm ▸ h 1
  have c : (10:ℝ)^80 ≤ wt (third X 2) := (third_weight X 2).symm ▸ h 2
  have ab := (third_bill X 0 1 (by decide)).unit a b
  have ac := (third_bill X 0 2 (by decide)).unit a c
  have bc := (third_bill X 1 2 (by decide)).unit b c
  norm_num at ab ac bc
  linarith only [ab,ac,bc,defect_thirds X]

private theorem round_nat {a b : ℕ} (h : 2*(a:ℝ) ≤ 2*(b:ℝ)+3) :
    (a:ℝ) ≤ (b:ℝ)+1 := by
  have hh : 2*a ≤ 2*b+3 := by exact_mod_cast h
  exact_mod_cast (show a ≤ b+1 by omega)

/-- Half the deficit minus three halves of the number of missing pairs
is integral, since the total square is the diagonal product plus twice
the cyclic product. -/
private theorem round_credit (X : ISet) (h : -defect X ≤ 3) :
    -defect X/2 - 3*missing X/2 ≤ 1 := by
  have tr := trit_balance (bins X 1)
  rw [bins_tot X (Or.inl rfl)] at tr
  let a := 3 * (triples X X X 0).card
  let b := fun i : Fin 3 => (slice X 3 (residue 1 i)).card
  let c := 2 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) +
    (b 0 * b 1 + b 1 * b 2 + b 2 * b 0)
  have ea : (a:ℝ) = 3*hits X X X 0 := by simp [a,hits]
  have ec : (c:ℝ) = 2*pair (bins X 1) (bins X 1) + cyc (bins X 1) (bins X 1) := by
    simp only [c,b,pair,cyc,bins_at,wt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have ee : -defect X/2 - 3*missing X/2 = (a:ℝ) - c := by
    rw [ea,ec,defect,missing]
    linarith only [tr]
  have hr := round_nat (a := a) (b := c) (by linarith only [ee,h,missing_nonneg X])
  linarith only [ee,hr]

theorem reverse_credit (X : ISet) (hw : (10:ℝ)^82 ≤ wt X) :
    -defect X/2 - 3*missing X/2 ≤ 1 := by
  have hD := (estimates X).1
  rcases le_total ceiling (missing X) with h | h
  · linarith only [h,hD.1,missing_nonneg X]
  have hm : missing X ≤ 1000000*wt X := by unfold ceiling at h; linarith only [h,hw]
  apply round_credit X
  apply three_large
  intro i
  have g := trit_large (s := 1) (Or.inl rfl) (by linarith only [hw]) hm hD i
  linarith only [g,hw]

end TruthMines.Results.AffineTriples
