module

public import TruthMines.Results.BlackwellPulse.Rounds

/-!
# A family of perfectly decoded exchanges

The reverse message consists of a matrix of data bits with no
all-zero column, plus one ordinary tag per row. The forward
message selects a column. Every column has a hit, so the first
hit protocol always identifies the forward message.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
variable {A B : Type} {L r t n : ℕ}

abbrev Payload (L r t : ℕ) := (Fin L → Letter t) × (Fin t → Letter r)

def rows (p : Payload L r t) : Stream L r t :=
  fun j ↦ (fun i ↦ (p.1 i).val j,p.2 j)

theorem rows_injective : Function.Injective (rows (L := L) (r := r) (t := t)) := by
  intro p q he
  refine Prod.ext (funext fun i ↦ Subtype.ext (funext fun j ↦ ?_)) (funext fun j ↦ ?_)
  · exact congrFun (congrArg Prod.fst (congrFun he j)) i
  exact congrArg Prod.snd (congrFun he j)

theorem column (p : Payload L r t) (i : Fin L) : sees i (rows p) := by
  by_contra hn
  apply (p.1 i).property
  funext j
  change (p.1 i).val j = false
  exact Bool.eq_false_iff.mpr (fun h ↦ hn ⟨j,h⟩)

def Perfectly (A B : Type) (n : ℕ) := Talk n (fun (_ : A) (b : B) ↦ b) (fun a _ ↦ a)

theorem matrix [NeZero L] [NeZero r] [NeZero t] :
    Perfectly (Fin L) (Payload L r t) (duration L r t) := by
  obtain ⟨g,ht,he⟩ := play (L := L) (r := r) t
  have hh (i : Fin L) (p : Payload L r t) : g i (rows p) = i := he i _ (column p i)
  have hd : ∀ p : Payload L r t, Function.invFun rows (rows p) = p :=
    Function.leftInverse_invFun rows_injective
  simpa only [Perfectly,hh,hd,id] using (ht.pre id rows).post
    (fun _ ↦ Function.invFun rows) (fun _ i ↦ i)

theorem Perfectly.pad (h : Perfectly A B n) (k : ℕ) :
    Perfectly A (B × Word Bool k) (n+k) := by
  have h₀ := Talk.pre h id (Prod.fst : B × Word Bool k → B)
  have h₁ := (transmit A (B := Word Bool k) (k := k) (by simp [Word])).pre id
    (Prod.snd : B × Word Bool k → Word Bool k)
  exact (h₀.parallel h₁).post (fun _ z ↦ z) (fun _ z ↦ z.1)

theorem payload_card (L r t : ℕ) : Fintype.card (Payload L r t) =
    (2^t-1)^L * (2^r-1)^t := by
  simp only [Payload,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,letter_card]

private theorem retain {m k : ℕ} (hm : 2*m ≤ 2^k) :
    (↑(2^k-1 : ℕ) : ℝ)^m ≥ ((2:ℝ)^k)^m / 2 := by
  have hp : (0:ℝ) < 2^k := by positivity
  have hu : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hn : (2:ℝ)*m ≤ 2^k := by exact_mod_cast hm
  have hg : (-2:ℝ) ≤ -(1/(2:ℝ)^k) := by
    have hh := (div_le_iff₀ hp).mpr (show (1:ℝ) ≤ 2 * 2^k by linarith)
    linarith
  have hh := one_add_mul_le_pow hg m
  have hq : (1:ℝ)/2 ≤ (1+ -(1/(2:ℝ)^k))^m := by
    refine le_trans ?_ hh
    field_simp
    linarith
  rw [Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ)^k-1 = (1+ -(1/(2:ℝ)^k))*2^k := by field_simp; ring
  rw [he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg hp.le m)]

theorem reverse_size (hL : 2*L ≤ 2^t) (ht : 2*t ≤ 2^r) :
    (t:ℝ)*(L+r)*log 2 - 2*log 2 ≤ log (Fintype.card (Payload L r t)) := by
  have hh : ((2:ℝ)^(t*(L+r)))/4 ≤ Fintype.card (Payload L r t) := by
    rw [payload_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    have hu := mul_le_mul (retain hL) (retain ht) (by positivity) (by positivity)
    rw [mul_add,pow_add,pow_mul,mul_comm t r,pow_mul]
    linarith only [hu]
  have hm := log_le_log (by positivity) hh
  rw [log_div (by positivity) (by norm_num),log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow] at hm
  push_cast at hm
  exact hm


end TruthMines.BMC.Pulse
