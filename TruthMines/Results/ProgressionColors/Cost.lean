module

public import TruthMines.Results.ProgressionColors.Parameters

/-! # Counting the colors

All bounds here count bits, so independent records add and a table of
length n multiplies the cost of one entry by n. -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors

namespace Cost

variable {x y u v : ℕ}

theorem pair (h : x ≤ 2^u) (h' : y ≤ 2^v) : x*y ≤ 2^(u+v) := by
  rw [pow_add]
  exact Nat.mul_le_mul h h'

theorem table (n : ℕ) (h : x ≤ 2^u) : x^n ≤ 2^(u*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h n

theorem extra (h : x ≤ 2^u) : x+1 ≤ 2^(u+1) := by
  rw [pow_succ]
  have : 0 < (2:ℕ)^u := by positivity
  omega

end Cost

open Cost

variable {j t k m n D q p a b d : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
theorem Params.cost (h : Params j t k m n D q p a b d) :
    288^D * (D*q^2+1) * Fintype.card (Palette j k m p t a b d) ≤
      2^(10^30*t^32*j^2) := by
  obtain ⟨ht,_,_,hmk,_,_,hnp,hnD,hkD,_,hd,hd'⟩ := h.basic
  have hj := h.hj
  have hp : 0 < p := by rw [h.hp]; positivity
  have hn : p*t ≤ 2^(100*j) := hnp ▸ hnD.trans hd
  have h₁ := (Nat.le_mul_of_pos_right p (show 0 < t by omega)).trans hn
  have h₂ := (Nat.le_mul_of_pos_left t hp).trans hn
  have hM := pair (by decide : 10 ≤ 2^4) hn
  have two : 2 ≤ 2^1 := le_rfl
  have spread := pair h₂ (pair (extra (pair hM hn)) (pair two (table (17*p) (pair hn hM))))
  have mod : modulus p t ≤ 2^(7+100*j+100*j*4+1) :=
    extra (pair (pair (by decide : 100 ≤ 2^7) hn) (table 4 h₂))
  have mark := pair h₁ (table t mod)
  have inner := pair spread (pair h₂ (pair (table d mark) (table a mark)))
  have outer := table t (table b mark)
  have sel := table (32*(401*j)) (pair (hmk.trans (hkD.trans hd))
    (pair (table p (extra (le_refl (2^(9*k))))) (table (6*k+1) inner)))
  have all := table m (table (6*k+1) outer)
  have centers := table (5*k+1) (pair (table m (by decide : 4 ≤ 2^2))
    (table m (pair (le_refl (2^(400*j))) (pair two (le_refl (2^(10^11*k)))))))
  have digits := pair (table D (by decide : 288 ≤ 2^9))
    (extra (pair (hd.trans hd') (table 2 h.base.2.2.2.1)))
  simp only [Palette,PairPalette,Tagged,FullInner,FullOuter,Inner,Outer,SpreadTag,Packed,Marks,Fine,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  apply (pair digits (table 1024 (pair centers (pair sel all)))).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [h.hD,h.hn,h.hm,h.hk,h.hp,h.ha,h.hb,h.hd]
  conv_lhs => ring_nf
  have mon (i l : ℕ) (hi : i ≤ 32) (hl : l ≤ 2) :
      t^i*j^l ≤ t^32*j^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hi) (Nat.pow_le_pow_right hj hl)
  linarith only [mon 0 0 (by decide) (by decide), mon 0 1 (by decide) (by decide),
    mon 0 2 (by decide) (by decide), mon 10 0 (by decide) (by decide),
    mon 10 1 (by decide) (by decide), mon 11 0 (by decide) (by decide),
    mon 11 1 (by decide) (by decide), mon 11 2 (by decide) (by decide),
    mon 20 2 (by decide) (by decide), mon 21 0 (by decide) (by decide),
    mon 21 1 (by decide) (by decide), mon 21 2 (by decide) (by decide),
    mon 31 2 (by decide) (by decide), mon 32 0 (by decide) (by decide),
    mon 32 1 (by decide) (by decide), Nat.zero_le (t^32*j^2)]

end TruthMines.Results.ProgressionColors
