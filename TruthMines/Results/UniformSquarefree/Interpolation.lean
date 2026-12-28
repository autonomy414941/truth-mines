module

public import TruthMines.Results.UniformSquarefree.Pivot
public import TruthMines.Core.NumberTheory.PowerFree.PeriodicCRT

/-! # A large set of roots of a congruence contains a redundant root -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
noncomputable section
namespace UniformSquarefree

variable {p k : ℕ} [Fact p.Prime] {s : Finset ℕ} {a : ℕ}

lemma norm_sum {z : ℚ} (hz : 0 ≤ z) (f : ℕ → ℚ) (h : ∀ i ∈ s, padicNorm p (f i) ≤ z) :
    padicNorm p (∑ i ∈ s, f i) ≤ z := by
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact padicNorm.nonarchimedean.trans
      (max_le (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi)))

lemma criterion (f : ℤ[X]) (n : ℕ) :
    p^k ∣ value f n ↔
      padicNorm p ((f.map (Int.castRingHom ℚ)).eval (n : ℚ)) ≤ (p : ℚ)^(-(k : ℤ)) := by
  have he := eval_map_apply (p := f) (Int.castRingHom ℚ) (n : ℤ)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at he
  rw [he,← padicNorm.dvd_iff_norm_le,Int.natCast_dvd]
  rfl

theorem redundant {f : ℤ[X]} (hd : f.natDegree < #s)
    (hs : ∀ i ∈ s, p^k ∣ value f i)
    (ha : a ∈ s) (hw : ∀ i ∈ s, weight p s a ≤ weight p s i)
    (n : ℕ) (hn : ∀ i ∈ s, i ≠ a → padicNorm p ((n : ℚ) - a) ≤ padicNorm p ((a : ℚ) - i)) :
    p^k ∣ value f n := by
  let q := f.map (Int.castRingHom ℚ)
  let v : ℕ → ℚ := Nat.cast
  have hi : Set.InjOn v s := Nat.cast_injective.injOn
  have hq : q.degree < #s := degree_le_natDegree.trans_lt (by
    exact_mod_cast natDegree_map_le.trans_lt hd)
  rw [criterion]
  change padicNorm p (q.eval (n : ℚ)) ≤ _
  rw [Lagrange.eq_interpolate hi hq, Lagrange.interpolate_apply, eval_finsetSum]
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply norm_sum (by positivity)
  intro i his
  rw [eval_mul,eval_C,padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _)
    (basis_bound ha his (hw _ his) hn)).trans ((criterion f i).mp (hs i his))

end UniformSquarefree
