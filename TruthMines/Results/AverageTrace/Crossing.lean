module

public import TruthMines.Results.AverageTrace.Detection

/-!
# Probability that a deletion mask crosses a marker window boundary
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)

variable {α : Type} {n i : ℕ}

lemma sample_take (P : Experiment α) (h : i ≤ n) (f : List α → ℝ) :
    (sample P n).E (fun x => f (x.take i)) = (sample P i).E f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sample_split]
  apply econgr
  intro x hx
  have he := sample_len hx
  simp only [List.take_append_of_le_length he.ge,List.take_of_length_le he.le,
    Experiment.point_const]

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

def wobble (i : ℕ) (u : List Bool) :=
  (b.w:ℝ) ≤ |((u.take (i*b.C)).count true:ℝ) - (↑(i*b.C):ℝ)*rate p|

lemma interior {u : List Bool} (h : ∀ i ≤ k, ¬ b.wobble i u) : b.inside k u := by
  intro i hi
  have ha := (abs_lt.mp (lt_of_not_ge (h i hi.le))).2
  have hb := (abs_lt.mp (lt_of_not_ge (h (i+1) hi))).1
  have hp := rate_pos p
  have ht := Nat.floor_le (show 0 ≤ (↑(i*b.C):ℝ)*rate p by positivity)
  have hv := Nat.lt_floor_add_one ((↑(i*b.C):ℝ)*rate p)
  unfold position
  constructor
  · have hh : ((u.take (i*b.C)).count true:ℝ) <
        ↑⌊(↑(i*b.C):ℝ)*rate p⌋₊ + b.w + 1 := by linarith
    have hh' : (u.take (i*b.C)).count true < ⌊(↑(i*b.C):ℝ)*rate p⌋₊ + b.w + 1 := by
      exact_mod_cast hh
    omega
  have hs : (↑((i+1)*b.C):ℝ) = (↑(i*b.C):ℝ)+b.C := by rw [Nat.succ_mul,Nat.cast_add]
  have hh : (↑⌊(↑(i*b.C):ℝ)*rate p⌋₊:ℝ)+b.w+b.w ≤
      ((u.take ((i+1)*b.C)).count true:ℝ) := by
    rw [hs] at hb
    linarith [b.C_large]
  exact_mod_cast hh

def maskError (k : ℕ) := ((k:ℝ)+1) * (2 * exp (-(1/((k:ℝ)*b.c))^2*(↑(k*b.C):ℝ)/8))

lemma crossing (hk : 0 < k) :
    prob (sample (toss p) (k*b.C)) (fun u => ¬ b.inside k u) ≤ b.maskError k := by
  have hc : 0 < b.c := by have := b.c_three; omega
  let a := 1/((k:ℝ)*b.c)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 2 := by
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (1:ℝ) ≤ b.c := by exact_mod_cast hc
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
      (by norm_num)
  have he : a*(↑(k*b.C):ℝ) = b.w := by
    unfold a C
    rw [Nat.cast_mul,Nat.cast_mul]
    field_simp
  have hu := prob_union (sample (toss p) (k*b.C)) (range (k+1)) b.wobble
    (b := 2 * exp (-(a^2)*(↑(k*b.C):ℝ)/8)) fun i hi => by
      have hh := Nat.mul_le_mul_right b.C (Nat.le_of_lt_succ (mem_range.mp hi))
      have ht := count_tail p hh ha ha'
      rw [he] at ht
      unfold prob wobble
      rw [sample_take _ hh (fun v => ind
        ((b.w:ℝ) ≤ |(v.count true:ℝ) - (↑(i*b.C):ℝ)*rate p|))]
      exact ht
  rw [card_range,Nat.cast_succ] at hu
  refine (prob_mono ?_).trans hu
  intro u _ hn
  by_contra! h
  exact hn (b.interior fun i hi => h i (mem_range.mpr (by omega)))

end Marker

end

end TruthMines.Results.AverageTrace
