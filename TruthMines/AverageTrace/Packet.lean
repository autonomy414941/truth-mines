module

public import TruthMines.AverageTrace.Advance

/-!
# Translated packets of repeated uniform averages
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
variable {o h₀ D₀ J : ℕ}

abbrev Box (m l : ℕ) := Fin m → Fin l

def shift (f : Box m l) := ∑ i, (f i).val

lemma shift_le (f : Box m l) : shift f ≤ m*l := by
  simpa [shift] using (sum_le_sum (s := univ) (f := fun i => (f i).val)
    (g := fun _ => l) fun i _ => (f i).isLt.le)

/-- The m-fold convolution of a length-l box, positioned with an
offset J in [0,2ml]. The padding ml avoids negative indices. -/
def packet (m l d J i : ℕ) : ℝ :=
  (∑ f : Box m l, if d+J+shift f = m*l+i then (1:ℝ) else 0)/(l:ℝ)^m

lemma box_total (m : ℕ) (hl : 0 < l) :
    (∑ _f : Box m l, (1:ℝ))/(l:ℝ)^m = 1 := by
  simp only [Box,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_one]
  exact div_self (by positivity)

lemma packet_unit (hl : 0 < l) (m d J i : ℕ) : |packet m l d J i| ≤ 1 := by
  unfold packet
  rw [abs_of_nonneg (by positivity)]
  conv_rhs => rw [← box_total m hl]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => by split <;> norm_num

def partitions (m l d i : ℕ) :=
  ∑ J ∈ range (2*(m*l)+1), packet m l d J i

private lemma one_shift (f : Box m l) (d i : ℕ) :
    (∑ J ∈ range (2*(m*l)+1), if d+J+shift f = m*l+i then (1:ℝ) else 0) ≤ 1 := by
  by_cases hh : ∃ J ∈ range (2*(m*l)+1), d+J+shift f = m*l+i
  · obtain ⟨J,hJ,hj⟩ := hh
    rw [sum_eq_single_of_mem J hJ,ite_eq_left hj]
    intro k _ hne
    exact ite_eq_right (by omega)
  push Not at hh
  rw [sum_eq_zero (fun j hj => ite_eq_right (hh j hj))]
  norm_num

lemma partitions_le (hl : 0 < l) (m d i : ℕ) :
    0 ≤ partitions m l d i ∧ partitions m l d i ≤ 1 := by
  unfold partitions packet
  constructor
  · positivity
  rw [← sum_div,sum_comm]
  conv_rhs => rw [← box_total m hl]
  exact div_le_div_of_nonneg_right (sum_le_sum fun f _ => one_shift f d i) (by positivity)

lemma partitions_eq (hl : 0 < l) (hi : i ≤ m*l) (d : ℕ) :
    partitions m l d (d+i) = 1 := by
  unfold partitions packet
  rw [← sum_div,sum_comm]
  conv_rhs => rw [← box_total m hl]
  congr 1
  apply sum_congr rfl
  intro f _
  have hs := shift_le f
  let J := m*l+i-shift f
  have hj : d+J+shift f = m*l+(d+i) := by unfold J; omega
  have hm : J ∈ range (2*(m*l)+1) := mem_range.mpr (by unfold J; omega)
  rw [sum_eq_single_of_mem J hm,ite_eq_left hj]
  intro k _ hne
  exact ite_eq_right (by omega)

def boxMean (l : ℕ) (z : ℂ) := (∑ i ∈ range l, z^i)/(l:ℂ)

lemma box_power (m l : ℕ) (z : ℂ) :
    (boxMean l z)^m = (∑ f : Box m l, z^shift f)/(l:ℂ)^m := by
  have he := Fintype.prod_sum (κ := fun _ : Fin m => Fin l)
    (fun _ i => z^i.val)
  simp only [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at he
  rw [boxMean,div_pow,← Fin.sum_univ_eq_sum_range (fun i => z^i)]
  exact congrArg (· / (l:ℂ)^m) he

end

end TruthMines.AverageTrace
