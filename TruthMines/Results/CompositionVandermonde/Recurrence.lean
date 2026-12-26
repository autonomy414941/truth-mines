module

public import TruthMines.Results.CompositionVandermonde.Rates
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Alphabet-projection recurrence for histogram collision counts

Projects the histogram collision count `(ties (q + 1) k).card` along the first symbol multiplicity
to obtain the exact one-dimensional binomial-square convolution `ties_card_eq_dp` used by the
inductive Local-CLT proof in `Asymptotic.lean`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CompositionVandermonde

open Finset Function

open TruthMines.Results.Composition

/-- Structural `ℕ` range sum `∑_{t < n} f(t)`. -/
def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, sum_range_succ]

/-- Recursive formula for `(ties q k).card = ∑_{u₁ + ⋯ + u_q = k} (k! / (u₁! ⋯ u_q!))²`. -/
def tiesCardDP : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | q + 1, k => sumRange (k + 1) (fun t ↦ (k.choose t) ^ 2 * tiesCardDP q (k - t))

private theorem collision_sum_nat (q k : ℕ) :
    (ties q k).card = ∑ u ∈ histograms q k, (fiber k u).card ^ 2 := by
  exact_mod_cast collision_sum q k

/-- Alphabet-induction identity `(ties q k).card = tiesCardDP q k`. -/
theorem ties_card_eq_dp (q k : ℕ) : (ties q k).card = tiesCardDP q k := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => exact ties_zero 0
    | succ k =>
      have hempty : IsEmpty (Core.InformationTheory.SubsetSum.Tuple (k + 1) (Fin 0)) :=
        ⟨fun v ↦ (v (true, 0)).elim0⟩
      simp [ties, tiesCardDP]
  | succ q ih =>
    rw [collision_sum_nat, tiesCardDP, sumRange_eq_sum]
    let S := (range (k + 1)).sigma (fun t ↦ histograms q (k - t))
    have hbij :
        (∑ p ∈ S, (k.choose p.1) ^ 2 * (fiber (k - p.1) p.2).card ^ 2) =
          ∑ u ∈ histograms (q + 1) k, (fiber k u).card ^ 2 := by
      refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro ⟨t, v⟩ hp
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hp ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
        omega
      · intro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
        have ht : t₁ = t₂ := by
          simpa using congrFun heq 0
        subst ht
        congr 1
        funext j
        simpa using congrFun heq j.succ
      · intro u hu
        rw [mem_histograms] at hu
        have hsplit : u 0 + ∑ j : Fin q, Fin.tail u j = k := by
          simpa [Fin.tail, Fin.sum_univ_succ] using hu
        refine ⟨⟨u 0, Fin.tail u⟩, ?_, Fin.cons_self_tail u⟩
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms]
        exact ⟨by omega, by omega⟩
      · intro ⟨t, v⟩ hp
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hp
        have htot : ∑ j : Fin (q + 1), Fin.cons t v j = k := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
          omega
        have hf1 := fiber_size (Fin.cons t v) htot
        have hf2 := fiber_size v hp.2
        have hprod : (∏ j : Fin (q + 1), (Fin.cons (α := fun _ ↦ ℕ) t v j).factorial) =
            t.factorial * ∏ j : Fin q, (v j).factorial := by
          rw [Fin.prod_univ_succ]
          simp
        have hchoose := (Nat.choose_mul_factorial_mul_factorial hp.1).symm
        have hmul_eq :
            (fiber k (Fin.cons t v)).card *
                (t.factorial * ∏ j : Fin q, (v j).factorial) =
              (k.choose t * (fiber (k - t) v).card) *
                (t.factorial * ∏ j : Fin q, (v j).factorial) := by
          calc
            (fiber k (Fin.cons t v)).card *
                (t.factorial * ∏ j : Fin q, (v j).factorial)
              = k.factorial := by rwa [← hprod]
            _ = k.choose t * t.factorial * (k - t).factorial := hchoose
            _ = k.choose t * t.factorial *
                  ((fiber (k - t) v).card * ∏ j : Fin q, (v j).factorial) := by
                rw [← hf2]
            _ = _ := by ring
        have hpos : 0 < t.factorial * ∏ j : Fin q, (v j).factorial :=
          Nat.mul_pos (Nat.factorial_pos t) (prod_pos (fun _ _ ↦ Nat.factorial_pos _))
        have hcard := (Nat.mul_right_cancel hpos hmul_eq).symm
        dsimp
        rw [← hcard, mul_pow]
    rw [← hbij, sum_sigma]
    apply sum_congr rfl
    intro t _
    dsimp
    rw [← mul_sum, ← collision_sum_nat, ih]

end TruthMines.Results.CompositionVandermonde

end
