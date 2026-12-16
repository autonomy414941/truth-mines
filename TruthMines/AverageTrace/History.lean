module

public import TruthMines.AverageTrace.Cover

/-!
# Stable realization of a history at one Fourier frequency
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {S U : List Tone} {T : Tone}
variable {G : List Gate} {g₀ : Gate}
variable {A C D : Curve} {ν : ℂ}
variable {M : ℝ}

def past (P : Mark) (z : ℂ) (x : Bits) :=
  ∑ i ∈ range x.length, z^(x.length-i)*readAt P x i

lemma past_append (P : Mark) (z : ℂ) (x : Bits) (b : Sym) :
    past P z (x++[b]) = z * past P z x + z * P b x := by
  rw [past,List.length_append,List.length_singleton,sum_range_succ,readAt_last,
    show x.length+1-x.length = 1 by omega,pow_one,past,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  rw [readAt_append P x _ ht,show x.length+1-i = x.length-i+1 by omega,pow_succ',mul_assoc]

lemma Live.past (hp : Live a δ r P) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hz : Disk a δ 1 z) :
    State a δ (r+1) (past P z) := by
  refine State.step (f := AverageTrace.past P z) (hz.weaken ha le_rfl hδ (by omega : 1 ≤ r+1)) (by simp [AverageTrace.past]) ?_
  intro b
  have ht : ‖z/4^r‖ ≤ 1 := by
    rw [norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
    exact (div_le_one (by positivity)).mpr ((hz.unit ha).trans (one_le_pow₀ (by norm_num)))
  convert (hp b).scale ht using 1
  funext x
  rw [past_append]
  ring

/-- Inclusive gates may add in the current letter. Both gate types
use the same factor two for normalization. -/
def historyMark (g : Gate) (z : ℂ) : Mark :=
  fun b x => (1/2)*past g.tone.mark z x + (if g.inclusive then 1/2 else 0)*g.tone.mark b x

lemma history_live (hp : Live b δ r g₀.tone.mark) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hz : Disk b δ 1 z) : Live b δ (r+1) (historyMark g₀ z) := by
  intro c
  apply State.mix (hp.past hb hδ hz) ((hp.weaken hb le_rfl hδ (Nat.le_succ r)) c)
  split <;> norm_num

lemma history_read (g : Gate) (z : ℂ) (x : Bits) (hj : j < x.length) :
    2*readAt (historyMark g z) x j =
      ∑ i ∈ range (g.len j), z^(j-i)*readAt g.tone.mark x i := by
  have hh : past g.tone.mark z (x.take j) =
      ∑ i ∈ range j, z^(j-i)*readAt g.tone.mark x i := by
    rw [past,List.length_take,Nat.min_eq_left hj.le]
    apply sum_congr rfl
    intro i hi
    rw [readAt_prefix g.tone.mark x (mem_range.mp hi)]
  rw [readAt,historyMark,hh,Gate.len]
  split
  · rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul,readAt]
    ring
  ring

lemma history_wave (g : Gate) (b : ℝ) (hz : ‖z‖ = 1) (x : Bits) (hj : j < x.length) :
    history b g (fun i => z^i) x j = 2*(z^j*readAt
      (historyMark g ((exp (-b):ℂ)*conj (g.tone.phase*z))) x j) := by
  rw [mul_left_comm,history_read _ _ _ hj,mul_sum,history]
  apply sum_congr rfl
  intro i hi
  have hu := (mem_range.mp hi).trans_le (g.bounds j).2
  have he : z^j*conj z^(j-i) = z^i := by
    have hh : j-i+i = j := by omega
    calc
      _ = (z^(j-i)*conj z^(j-i))*z^i := by rw [mul_right_comm _ (conj z ^ _),← pow_add,hh]
      _ = _ := by rw [← mul_pow,mul_star hz,one_pow,one_mul]
  simp only [map_mul,mul_pow]
  rw [← he]
  ring

end

end TruthMines.AverageTrace
