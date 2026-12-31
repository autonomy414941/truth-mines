module

public import TruthMines.Results.AverageTrace.Cover

/-!
# Stable realization of a history at one Fourier frequency
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}
variable {A C D : Curve σ} {ν : ℂ}
variable {M : ℝ}

/-- Inclusive gates may add in the current letter. Both gate types
use the same factor two for normalization. -/
def historyMark (g : Gate σ) (z : ℂ) : MarkOn σ :=
  fun b x => (1/2)*past g.tone.mark z x + (if g.inclusive then 1/2 else 0)*g.tone.mark b x

lemma history_live (hp : Live b δ r g₀.tone.mark) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hz : Disk b δ 1 z) : Live b δ (r+1) (historyMark g₀ z) :=
  Marks.history hp hb hδ hz g₀.inclusive

omit [Marks σ] in
lemma history_read (g : Gate σ) (z : ℂ) (x : List σ) (hj : j < x.length) :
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

omit [Marks σ] in
lemma history_wave (g : Gate σ) (b : ℝ) (hz : ‖z‖ = 1) (x : List σ) (hj : j < x.length) :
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
      _ = _ := by rw [← mul_pow,mul_conj_unit hz,one_pow,one_mul]
  simp only [map_mul,mul_pow]
  rw [← he]
  ring

end

end TruthMines.Results.AverageTrace
