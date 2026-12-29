module

public import TruthMines.Results.StabilizerBarrier.First
public import TruthMines.Results.StabilizerBarrier.Functional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of powers selected by orthogonal outcomes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem sq_sum_norm {ι E : Type} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

namespace Model

variable (M : Model Ω l m) {T : Finset (Label l)} {v : Vec Ω}
    {Y : Op Ω} {L : Label l → Op Ω} {g : ℕ}

def restrictedSum (a : Label l) : Op Ω := diag (M.changed a)

theorem restricted_step (a : Label l) (ha : (M.active a).card ≤ g)
    (D : Op Ω) (x : Vec Ω) :
    ‖D (M.restrictedSum a x)‖^2 ≤ g * ∑ i, ‖D (diag (M.h i) x)‖^2 := by
  unfold restrictedSum changed
  rw [diag_sum,LinearMap.sum_apply,map_sum]
  refine (sq_sum_norm ..).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr ha) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem counted_powers (h : M.frame.Split v T Y L)
    (hg : ∀ a ∈ T, (M.active a).card ≤ g) (r : ℕ) (x : Vec Ω) :
    ∑ a ∈ T, ‖L a ((M.restrictedSum a ^ r) x)‖^2 ≤
      (g * (m : ℝ)) ^ r * ‖x‖^2 := by
  induction r generalizing x with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,one_mul]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (h.squares x)
  | succ r ih =>
    simp only [pow_succ,Module.End.mul_apply]
    refine (sum_le_sum (s := T) (fun a ha =>
      M.restricted_step a (hg a ha) (L a * M.restrictedSum a ^ r) x)).trans ?_
    simp only [Module.End.mul_apply]
    rw [← mul_sum,sum_comm]
    calc
      _ ≤ (g : ℝ) * ∑ _i : Fin m, (g * (m : ℝ))^r * ‖x‖^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (ih (diag (M.h i) x)).trans ?_)
          (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (effect_bound M i x) 2) (by positivity)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]; ring

def rows (T : Finset (Label l)) (L : Label l → Op Ω) (r : ℕ) (x : Vec Ω) :
    PiLp 2 (fun _a : T => Vec Ω) :=
  WithLp.toLp 2 fun a => L a ((M.restrictedSum a ^ r) x)

theorem rows_sq (T : Finset (Label l)) (L : Label l → Op Ω) (r : ℕ) (x : Vec Ω) :
    ‖M.rows T L r x‖^2 = ∑ a ∈ T, ‖L a ((M.restrictedSum a ^ r) x)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_attach T (fun a => ‖L a ((M.restrictedSum a ^ r) x)‖^2)

theorem row_estimate (h : M.frame.Split v T Y L)
    (hg : ∀ a ∈ T, (M.active a).card ≤ g) (r : ℕ) (x : Vec Ω) :
    ‖M.rows T L r x‖ ≤ Real.sqrt (g * (m : ℝ)) ^ r * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [rows_sq,mul_pow,← pow_mul,Nat.mul_comm r 2,pow_mul,Real.sq_sqrt (by positivity)]
  exact M.counted_powers h hg r x

end Model

end TruthMines.Results.StabilizerBarrier
