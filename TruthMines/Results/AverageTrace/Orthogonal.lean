module

public import TruthMines.Results.AverageTrace.Packet
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier inversion on a sufficiently large cycle
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {ν : ℂ}
variable {M : ℝ}
variable {o h₀ D₀ J : ℕ}

lemma orthogonality (hw : IsPrimitiveRoot z n) (hi : i < n) (hj : j < n) :
    (∑ k ∈ range n, (z^k)^i*conj (z^k)^j)/(n:ℂ) = if j=i then 1 else 0 := by
  have hn : n ≠ 0 := by omega
  have hz := hw.norm'_eq_one hn
  by_cases he : j = i
  · subst j
    have hh (k : ℕ) : (z^k)^i*conj (z^k)^i = 1 := by
      rw [← mul_pow,mul_conj_unit (by rw [norm_pow,hz,one_pow]),one_pow]
    simp only [hh,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
    exact div_self (by exact_mod_cast hn)
  have he' : z^i*conj (z^j) ≠ 1 := by
    intro ht
    have hu := congrArg (· * z^j) ht
    rw [mul_assoc,conj_mul_unit (by rw [norm_pow,hz,one_pow]),mul_one,one_mul] at hu
    exact he (hw.pow_inj hj hi hu.symm)
  have hh (k : ℕ) : (z^k)^i*conj (z^k)^j = (z^i*conj (z^j))^k := by
    rw [mul_pow,← map_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm k i,Nat.mul_comm k j]
  have hp : (z^i*conj (z^j))^n = 1 := by
    rw [mul_pow,← map_pow,← pow_mul,← pow_mul,Nat.mul_comm i n,Nat.mul_comm j n,
      pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,map_one,one_mul]
  simp only [hh,geom_sum_eq he',hp,sub_self,zero_div,ite_eq_right he]

/-- Fourier coefficient before division by the order of the cycle. -/
def packetSpectrum (m l d J : ℕ) (t : ℝ) (z : ℂ) :=
  frame t (m*l) J * z^(m*l) * conj z^(d+J) * (boxMean l (exp t*conj z))^m

lemma spectrum_sum (m l d J i : ℕ) (t : ℝ) (z : ℂ) :
    packetSpectrum m l d J t z * z^i =
    (∑ f : Box m l, frame t (m*l) (J+shift f) *
      (z^(m*l+i)*conj z^(d+J+shift f)))/(l:ℂ)^m := by
  rw [packetSpectrum,box_power,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul]
  congr 1
  apply sum_congr rfl
  intro f _
  have hh := frame_step t (m*l) (show J ≤ J+shift f by omega)
  rw [Nat.add_sub_cancel_left] at hh
  rw [← hh,mul_pow,pow_add z (m*l) i,pow_add (conj z)]
  ring

lemma packet_invert (hz : IsPrimitiveRoot z n) (hl : d+J+m*l < n) (hi : m*l+i < n)
    (t : ℝ) :
    trig (range n) (fun k => packetSpectrum m l d J t (z^k)/(n:ℂ)) (z ^ ·) i =
      tilt (packet m l d J) t d i := by
  simp only [trig,div_mul_eq_mul_div,spectrum_sum]
  rw [← sum_div,← sum_div,sum_comm,div_right_comm,sum_div,sum_div]
  rw [tilt,packet,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro f _
  rw [← mul_sum,mul_div_assoc,orthogonality hz hi
    (show d+J+shift f < n by have := shift_le f; omega)]
  by_cases he : d+J+shift f = m*l+i
  · have hh : ((J+shift f:ℕ):ℝ)-((m*l:ℕ):ℝ) = i-(d:ℝ) := by
      have hh := congrArg (Nat.cast (R := ℝ)) he
      push_cast at hh ⊢
      linarith
    rw [frame,hh]
    simp [he,frame]
  simp [he]

end

end TruthMines.Results.AverageTrace
