module
public import TruthMines.Results.DistributedReadoutBarrier.FlagOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Action of a flag on the whole space, including the two endpoint spaces. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {S : ℕ → ColSpace β} {A B T : Op β} {n j : ℕ} {a b : ℂ}

omit [DecidableEq β] in
public theorem adj_mul (h : acts A a T) :
    (Aᴴ * A) * T = (↑(‖a‖^2 : ℝ):ℂ) • T := by
  rw [Matrix.mul_assoc,h.1,Matrix.mul_smul,h.2,smul_smul,Complex.star_def,
    Complex.mul_conj',Complex.ofReal_pow]

omit [DecidableEq β] in
public theorem mul_adj (h : acts A a T) :
    (A * Aᴴ) * T = (↑(‖a‖^2 : ℝ):ℂ) • T := by
  rw [Matrix.mul_assoc,h.2,Matrix.mul_smul,h.1,smul_smul,Complex.star_def,
    Complex.conj_mul',Complex.ofReal_pow]

omit [DecidableEq β] in
public theorem sub_action (h : acts A a T) (g : acts B b T) :
    acts (A-B) (a-b) T := by
  constructor
  · rw [Matrix.sub_mul,h.1,g.1,sub_smul]
  · rw [Matrix.conjTranspose_sub,Matrix.sub_mul,h.2,g.2,star_sub,sub_smul]

public theorem sum_steps (S : ℕ → ColSpace β) (h : A * proj (S 0) = B * proj (S 0))
    (hs : ∀ i < n, A * (proj (S (i+1))-proj (S i)) =
      B * (proj (S (i+1))-proj (S i))) (he : A * (1-proj (S n)) = B * (1-proj (S n))) :
    A = B := by
  have hc (i : ℕ) (hi : i ≤ n) : A * proj (S i) = B * proj (S i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have hi' := hs i hi
      rw [Matrix.mul_sub,Matrix.mul_sub,ih (by omega)] at hi'
      exact sub_left_inj.mp hi'
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,hc n le_rfl] at he
  exact sub_left_inj.mp he

public theorem flag_unitary {c : ℕ → ℂ} (hs : Monotone S) (hc : c n = 1)
    (hu : ∀ i, ‖c i‖ = 1) :
    let U := phaseFlag S n c
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  let U := phaseFlag S n c
  have each (T : Op β) (k : ℕ) (ht : within S n k T) :
      Uᴴ * U * T = 1 * T ∧ U * Uᴴ * T = 1 * T := by
    have hv : acts U (c k) T := evaluate ht hc
    simp only [adj_mul hv, mul_adj hv,hu,one_pow,Complex.ofReal_one,one_smul,Matrix.one_mul,and_self]
  have h0 := each _ _ (on_first hs)
  have hn := each _ _ (on_last hs)
  have step (i : ℕ) (hi : i < n) : within S n (i+1) (proj (S (i+1)) - proj (S i)) :=
    on_step hi (fun j hj => hs (by omega)) (fun j hj _ => hs hj) (hs (by omega))
  exact ⟨sum_steps S h0.1 (fun i hi => (each _ _ (step i hi)).1) hn.1,
    sum_steps S h0.2 (fun i hi => (each _ _ (step i hi)).2) hn.2⟩

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
