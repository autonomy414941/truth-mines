module

public import TruthMines.Results.CrossPolytopePacking.Translate
public import TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions

/-!
# Congruences from projected spherical tests

Color by total exponent and by a product of odd prime powers modulo
a power of two. Equal totals make the two one-sided distances equal.
-/

open Finset Real TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
open scoped Classical
@[expose] public noncomputable section

namespace TruthMines.Results.CrossPolytopePacking

variable {ι W : Type} [Fintype ι] [Fintype W] {s X : ℝ} {F : W → ι → ℕ}

private lemma colors (n m : ℕ) (hscale : log s + 1.99762 = log X + 1.10252)
    (ht : 4 * (n*s^2+1) < exp (0.00002*n))
    (hm : (2 : ℝ)^m ≤ 4 * exp (n*log X+n)) :
    ((⌊n*s^2⌋₊ : ℝ)+1) * 2^m * exp (0.10250 * n) <
      exp (n * (log s + 1.99762)) := by
  calc
    _ ≤ (n*s^2+1) * (4 * exp (n*log X+n)) * exp (0.10250 * n) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = 4 * (n*s^2+1) * exp (n*log X+n + 0.10250 * n) := by rw [exp_add (n*log X+n)]; ring
    _ < exp (0.00002*n) * exp (n*log X+n + 0.10250 * n) :=
      mul_lt_mul_of_pos_right ht (exp_pos _)
    _ = _ := by rw [← exp_add, hscale]; congr 1; ring

theorem congruence (h : Good s F) (p : ι → ℕ) (hx : 1 ≤ X)
    (hscale : log s + 1.99762 = log X + 1.10252)
    (ht : 4 * (Fintype.card ι * s^2+1) < exp (0.00002 * Fintype.card ι)) :
    ∃ (m : ℕ) (x y : ι → ℕ),
      Fintype.card ι * log X + Fintype.card ι + log 2 ≤ m * log 2 ∧
      x ≠ y ∧ value p x ≡ value p y [MOD 2^m] ∧
      wordDist x y ≤ 0.85172 * s * Fintype.card ι ∧
      wordDist y x ≤ 0.85172 * s * Fintype.card ι := by
  let n := Fintype.card ι
  obtain ⟨m, _, hlo, hhi⟩ := choose_power (u := n*log X+n)
    (add_nonneg (mul_nonneg (by positivity) (log_nonneg hx)) (by positivity))
  let c (x : W) : Fin (⌊n*s^2⌋₊ + 1) × Fin (2^m) :=
    (⟨∑ i, F x i, Nat.lt_succ_of_le (Nat.le_floor (by
      rw [Nat.cast_sum]
      exact (sum_le_sum (fun i _ => h.bounded x i)).trans_eq (by simp [n])))⟩,
      ⟨value p (F x) % 2^m, Nat.mod_lt _ (by positivity)⟩)
  obtain ⟨x, y, hxy, he, hd⟩ := h.collide id c (by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    exact (colors n m hscale ht hhi).trans_le h.many)
  have e : ∑ i, F x i = ∑ i, F y i := congrArg (fun z => z.1.val) he
  have hm : value p (F x) ≡ value p (F y) [MOD 2^m] := by
    change value p (F x) % 2^m = value p (F y) % 2^m
    exact congrArg (fun z => z.2.val) he
  simp only [id_eq] at hd
  rw [← wordDist_add, wordDist_comm_of_sum_eq e] at hd
  refine ⟨m, F x, F y, hlo, h.inj.ne hxy, hm, ?_, ?_⟩
  · rw [wordDist_comm_of_sum_eq e]
    linarith
  · linarith

end TruthMines.Results.CrossPolytopePacking
