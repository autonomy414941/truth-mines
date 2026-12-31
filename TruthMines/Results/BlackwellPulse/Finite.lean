module

public import TruthMines.Results.BlackwellPulse.Matrix
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions

/-!
# Finite operating points

Pad the perfect exchange with reverse-only uses to spend a
specified fraction d of reverse capacity. The length is the
ceiling of (r+2)/d, provided the exchange fits into that length.
The forward rate is at least d log L / (r+3) in nats.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
variable {A B : Type} {n L t r : ℕ}

theorem Perfectly.pair [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {a b : ℝ} (h : Perfectly A B n) (hn : 0 < n)
    (hu : n*a ≤ log (Fintype.card A)) (hv : n*b ≤ log (Fintype.card B)) :
    ZeroErrorPair a b := by
  intro ε hε
  let i := Fintype.equivFin A
  let j := Fintype.equivFin B
  have ht := (Talk.pre h i.symm j.symm).post (fun _ z ↦ j z) (fun _ z ↦ i z)
  have he : 0 ≤ (n:ℝ)*ε := by positivity
  exact ⟨_,_,_,hn,Fintype.card_pos,Fintype.card_pos,by linarith,by linarith,_,_,ht,
    fun x y ↦ ⟨j.apply_symm_apply y,i.apply_symm_apply x⟩⟩

private theorem reverse_log [NeZero t] [NeZero r] (hL : 2*L ≤ 2^t) (ht : 2*t ≤ 2^r)
    (hn : duration L r t ≤ n) :
    ((n:ℝ) - (r+2))*log 2 ≤
      log (Fintype.card (Payload L r t × Word Bool (n-duration L r t))) := by
  have hp : (0:ℝ) < Fintype.card (Payload L r t) := Nat.cast_pos.mpr Fintype.card_pos
  have hword : 0 < (Fintype.card (Word Bool (n-duration L r t)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_prod,Nat.cast_mul,log_mul hp.ne' hword.ne']
  have hw (k : ℕ) : Fintype.card (Word Bool k) = 2^k := by simp [Word]
  rw [hw,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_sub hn,duration]
  push_cast
  linarith only [reverse_size hL ht]

theorem finite_point [NeZero L] [NeZero t] [NeZero r] {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hL : 2*L ≤ 2^t) (ht : 2*t ≤ 2^r) (hn : duration L r t * d ≤ (r:ℝ)+2) :
    ZeroErrorPair (d*log L/(r+3)) ((1-d)*log 2) := by
  let N := ⌈((r:ℝ)+2)/d⌉₊
  have hu : (r:ℝ)+2 ≤ (N:ℝ)*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hv : (N:ℝ)*d ≤ (r:ℝ)+3 := by
    have hh : (N:ℝ) < ((r:ℝ)+2)/d+1 := Nat.ceil_lt_add_one (by positivity)
    have he := mul_lt_mul_of_pos_right hh hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at he
    linarith
  have hp : duration L r t ≤ N :=
    Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_left₀ hd).mp (hn.trans hu))
  have hN : 0 < N := by
    have hr := NeZero.pos r
    unfold duration at hp
    omega
  have hh := (matrix (L := L) (r := r) (t := t)).pad (N-duration L r t)
  rw [Nat.add_sub_of_le hp] at hh
  apply hh.pair hN
  · rw [Fintype.card_fin,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hv (log_natCast_nonneg L)]
  refine le_trans ?_ (reverse_log hL ht hp)
  linarith only [mul_le_mul_of_nonneg_right hu (log_pos (by norm_num : (1:ℝ) < 2)).le]


end TruthMines.BMC.Pulse
