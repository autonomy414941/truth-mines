module

public import TruthMines.Results.SphericalPoints.Domain

/-!
# Polynomial bound for the number of admissible residue classes
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {s : Signature} {e : Equation}

lemma Chart.classes_le (f : Chart s e) : #f.classes ≤ f.period^2 := by
  refine (card_le_univ _).trans_eq ?_
  rw [Fintype.card_prod, ZMod.card, sq]

namespace Small

def periodBound (s : Signature) (e : Equation) :=
  (denom s : ℝ) * s.m * (e.W * e.W * e.W ^ resExp s * e.W ^ resExp s)

lemma periodBound_mem (s : Signature) : periodBound s ∈ (budget id).growth := by
  let w := budget (id : Equation → Equation)
  let c := (denom s : ℝ) * s.m
  have hc : (fun _ : Equation => c) ∈ w.growth := w.bounded |c| (fun _ => le_rfl)
  have he := w.growth.pow_mem w.size_mem (resExp s)
  exact w.growth.mul_mem hc (w.growth.mul_mem
    (w.growth.mul_mem (w.growth.mul_mem w.size_mem w.size_mem) he) he)

theorem period_le (f : Small s e) : (f.val.period : ℝ) ≤ periodBound s e := by
  rw [Chart.period, Nat.cast_mul, Nat.cast_mul, periodBound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (f.val.bad.natAbs : ℝ) = |(f.val.bad : ℝ)| := by simp
  rw [he, Chart.bad, Int.cast_mul, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, abs_mul]
  have hw := e.pos
  exact mul_le_mul (mul_le_mul (mul_le_mul (e.upper .a) (e.upper .b) (abs_nonneg _) hw.le)
    f.bounds.1.1 (abs_nonneg _) (by positivity)) f.bounds.2.1 (abs_nonneg _) (by positivity)

lemma classes_le (f : Small s e) :
    (#f.val.classes : ℝ) ≤ (periodBound s e)^2 :=
  (Nat.cast_le.mpr f.val.classes_le).trans (by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) f.period_le _)

end Small

end SphericalPoints
