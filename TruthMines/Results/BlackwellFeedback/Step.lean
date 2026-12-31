module

public import TruthMines.Results.BlackwellFeedback.Union
public import TruthMines.Results.BlackwellFeedback.Binomial

/-!
# A finite rate improvement criterion

The first word has length 3m. Reserve k=(2−w)m further uses to
exchange bin labels, or to query the union. The final two rounds of
requests and answers together cost at most 4t, where m=10⁸t.
All constants leave explicit slack for the finite coloring bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical

def slope (w : ℝ) := log (1/(1-w)) + w*log ((1-w)/w)

structure Step (r s w : ℝ) : Prop where
  pos : 0 < w
  half : w ≤ 1/2
  budget : slope w + 0.00005*log 2 ≤ r * (2-w)*log 2
  rate : s*(5-w+0.00000004)*log 2 ≤ 3*log 3-(2+0.00000001)*log 2

def limitSize : ℕ := 100000

variable {m t k : ℕ} {r s w : ℝ}

private theorem crude {n i : ℕ} (hi : i ≤ n) : log (n.choose i) ≤ n*log 2 := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_two_pow n i)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hi)
  exact (log_le_log hn hh).trans_eq (log_pow ..)

theorem Step.enough {C : Type} [Fintype C] [Nonempty C] (h : Step r s w)
    (hm : 0 < m) (hk : (k : ℝ) = (2-w)*m)
    (hc : r*k*log 2 ≤ log (Fintype.card C)) {i : ℕ} (hi : i+k ≤ 2*m) :
    Fintype.card (Source m) * (m.choose i)^(limitSize+1) < Fintype.card C ^ limitSize := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hv : (i : ℝ) ≤ w*m := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hi
    push_cast at hh
    linarith only [hh,hk]
  have hi' : i ≤ m := Nat.cast_le (α := ℝ) |>.mp
    (hv.trans (mul_le_of_le_one_left hm'.le (by linarith [h.half])))
  have hl := list_log h.pos h.half hv
  have hc' : (m:ℝ)*slope w + 0.00005*(m*log 2) ≤ log (Fintype.card C) := by
    rw [hk] at hc
    linarith only [hc,mul_le_mul_of_nonneg_right h.budget hm'.le]
  have hp := mul_pos hm' (log_pos (by norm_num : (1:ℝ)<2))
  have hs : log (Fintype.card (Source m)) ≤ 3*(m*log 2) := by
    rw [source_card]
    simpa [mul_assoc] using crude (show m ≤ 3*m by omega)
  let : Nonempty (Source m) := source_nonempty m
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hi')
  have hsource : 0 < (Fintype.card (Source m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcap : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    ← log_lt_log_iff (mul_pos hsource (pow_pos hn _)) (pow_pos hcap _),
    log_mul hsource.ne' (pow_ne_zero _ hn.ne'),log_pow,log_pow]
  change log (m.choose i) ≤ (m : ℝ) * slope w at hl
  norm_num only [limitSize,Nat.cast_succ,Nat.cast_ofNat]
  linarith only [hc',hl,hp,hs,crude hi']

theorem Step.yield_rate (h : Step r s w) (hm : m = 100000000*t)
    (hk : (k : ℝ) = (2-w)*m) (ht : 3*m+1 ≤ 2^t) :
    s * (↑(3*m+(k+4*t) : ℕ) : ℝ) * log 2 ≤ log (Fintype.card (Source m)) := by
  have he : (t : ℝ) = 0.00000001*m := by rw [hm]; push_cast; ring
  have hh := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hh
  have hl := (log_le_log (by positivity) hh).trans_eq (log_pow ..)
  apply le_trans _ (message_log m)
  push_cast
  rw [hk,he]
  rw [he] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right h.rate (Nat.cast_nonneg (α := ℝ) m)]


end TruthMines.BMC.Feedback
