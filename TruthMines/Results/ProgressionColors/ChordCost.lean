module

public import TruthMines.Results.ProgressionColors.ChordConstruction
public import TruthMines.Results.ProgressionColors.Cost

/-! # The cost of the dyadic cuts, individual marks and shell labels -/

@[expose] public section

namespace TruthMines.Results.ProgressionColors.Chord
open Cost

variable {j t k m n D q p a b : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem Params.cost (h : Params j t k m n D q p a b) :
    288^D * (D*q^2+1) * Fintype.card (Palette j k m n p t a b) ≤
      2^(10^30*t^23*j^3) := by
  obtain ⟨ht,hjt,_,hmk,_,_,hnp,hnD,hkD,_,hd,hd'⟩ := h.shell.basic
  have hj := h.hj
  have hn := hnD.trans hd
  have hp : 0 < p := by rw [h.hp]; positivity
  have h₂ : t ≤ 2^(100*j) := (Nat.le_mul_of_pos_left _ hp).trans (hnp ▸ hn : p*t ≤ _)
  have hc : copies (10*j) ≤ 2^(7*j) := by
    apply (show copies (10*j) ≤ 2^5*t by unfold copies; omega).trans
    rw [h.ht, show (4:ℕ)=2^2 by decide, ←pow_mul, ←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hi : p*copies (10*j)*t ≤ 2^(100*j+7*j) := by
    rw [mul_right_comm, ←hnp]
    exact pair hn hc
  have hM := pair (by decide : 10 ≤ 2^4) hi
  have two : 2 ≤ 2^1 := le_rfl
  have guard := pair h₂ (pair (extra (pair hM hi))
    (pair two (table (17*(p*copies (10*j))) (pair hi hM))))
  have mod := extra (pair (pair (by decide : 10000 ≤ 2^14) hn) (table 3 h₂))
  have mark := pair hn mod
  have inner := table (6*k+1) (pair guard (table a mark))
  have outer := table (6*k+1) (table t (table b mark))
  have sel := table (32*(401*j)) (pair (hmk.trans (hkD.trans hd)) inner)
  have all := table m outer
  have centers := table (5*k+1) (pair (table m (by decide : 4 ≤ 2^2))
    (table m (pair (le_refl (2^(400*j))) (pair two (le_refl (2^(10^11*k)))))))
  have digits := pair (table D (by decide : 288 ≤ 2^9))
    (extra (pair (hd.trans hd') (table 2 h.shell.base.2.2.2.1)))
  simp only [Palette,ShellPalette,Tagged,Long,Short,InnerTag,OuterTag,Guard,SpreadTag,Packed,
    Readings,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  unfold modSize
  apply (pair digits (table 1024 (pair centers (pair sel all)))).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [h.hD,h.hn,h.hm,h.hk,h.hp,h.ha,h.hb]
  unfold copies
  conv_lhs => ring_nf
  have mon (i l : ℕ) (hi : i ≤ 23) (hl : l ≤ 3) :
      t^i*j^l ≤ t^23*j^3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hi) (Nat.pow_le_pow_right hj hl)
  linarith only [mon 0 0 (by decide) (by decide), mon 0 1 (by decide) (by decide),
    mon 0 2 (by decide) (by decide), mon 7 0 (by decide) (by decide),
    mon 7 1 (by decide) (by decide), mon 8 0 (by decide) (by decide),
    mon 8 1 (by decide) (by decide), mon 8 2 (by decide) (by decide),
    mon 15 0 (by decide) (by decide), mon 15 1 (by decide) (by decide),
    mon 15 2 (by decide) (by decide), mon 15 3 (by decide) (by decide),
    mon 23 0 (by decide) (by decide), mon 23 1 (by decide) (by decide),
    mon 23 2 (by decide) (by decide), mon 23 3 (by decide) (by decide)]

end TruthMines.Results.ProgressionColors.Chord
