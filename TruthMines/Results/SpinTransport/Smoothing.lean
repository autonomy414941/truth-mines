module

public import TruthMines.Results.SpinTransport.Shift

/-!
# Subtracting the smoothed charge

Independent translations replace each individual spin by a block spin.
We leave both tensors unnormalized in the smoothing length, so the main
current pairing has order `m * l^2`.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

def tail (n p m l : ℕ) :=
  ∑ j ∈ range m, box n x p j l * block n y (p+j) l

def smoothed (n p m l : ℕ) := (m:ℝ)⁻¹ • ∑ a ∈ range m, tail n (p+a) m l

def test (n p m l : ℕ) := ((l:ℝ)^2) • charge n p m - smoothed n p m l

variable {n p m l : ℕ}

theorem tail_expand (n p m l : ℕ) :
    tail n p m l = ∑ j ∈ range m, ∑ i ∈ range j, ∑ u ∈ range l, ∑ v ∈ range l,
      spin n x (p+(i+u)+1) * spin n y (p+(j+v)+1) := by
  simp only [tail, box, block, sum_mul]
  simp only [mul_sum, Nat.add_assoc]

private lemma cross {A : Type*} [AddCommMonoid A] (m l : ℕ) (f : ℕ → ℕ → ℕ → A) :
    ∑ j ∈ range m, ∑ i ∈ range j, ∑ u ∈ range l, f i j u =
      ∑ u ∈ range l, ∑ j ∈ range m, ∑ i ∈ range j, f i j u := by
  rw [sum_comm (s := range l)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem tail_sheets (n p m l : ℕ) :
    tail n p m l = ∑ u ∈ range l, ∑ v ∈ range l, sheet n p m u v := by
  rw [tail_expand, cross]
  exact sum_congr rfl fun _ _ => cross ..

private lemma tail_error (h : p+m+l < n) :
    size (((l:ℝ)^2) • area n p m - tail n p m l) ≤
      l^2 * (4 * Real.sqrt ((m:ℝ)*l)) := by
  have he : ((l:ℝ)^2) • area n p m - tail n p m l =
      ∑ u ∈ range l, ∑ v ∈ range l, (area n p m - sheet n p m u v) := by
    rw [tail_sheets]
    simp only [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, pow_two]
  rw [he, pow_two, mul_assoc]
  refine (size_sum_le _ _ (c := l * (4 * Real.sqrt ((m:ℝ)*l))) ?_).trans_eq
    (by rw [card_range])
  intro u hu
  refine (size_sum_le _ _ (c := 4 * Real.sqrt ((m:ℝ)*l)) ?_).trans_eq (by rw [card_range])
  intro v hv
  exact sheet_error (mem_range.mp hu).le (mem_range.mp hv).le h

theorem test_size (hm : 0 < m) (h : p+2*m+l < n) :
    size (test n p m l) ≤ l^2 * (4 * Real.sqrt ((m:ℝ)*l)) := by
  rw [test, charge, smoothed, smul_comm, ← smul_sub, Finset.smul_sum, ← sum_sub_distrib]
  exact size_avg hm _ (fun i hi => tail_error (by omega))

end TruthMines.Results.SpinTransport
