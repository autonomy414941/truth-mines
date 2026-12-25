module

public import TruthMines.Results.AlternatingSperner.Cycle
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset Filter Real
open scoped Topology Classical

namespace TruthMines.Results.AlternatingSperner

variable {V : Type} {D : V → V → Prop}

section
variable [Fintype V] [Nonempty V]

private def cost (D : V → V → Prop) (n : ℕ) := -Real.log (transitiveNumber D n)

private theorem fekete (hd : ∀ x, ¬ D x x) : Subadditive (cost D) := by
  intro m n
  have hm : 0 < (transitiveNumber D m : ℝ) := Nat.cast_pos.mpr (number_pos hd m)
  have hn : 0 < (transitiveNumber D n : ℝ) := Nat.cast_pos.mpr (number_pos hd n)
  unfold cost
  rw [← neg_add, neg_le_neg_iff, ← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log (mul_pos hm hn) (by exact_mod_cast supermultiplicative hd m n)

private theorem bounded_below (hd : ∀ x, ¬ D x x) :
    BddBelow (Set.range fun n => cost D n / n) := by
  refine ⟨-Real.log (Fintype.card V), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.log_natCast_nonneg (Fintype.card V)
  · have hh : Real.log ↑(transitiveNumber D n) ≤ Real.log ((Fintype.card V : ℝ) ^ n) :=
      Real.log_le_log (Nat.cast_pos.mpr (number_pos hd n)) (by exact_mod_cast number_le hd n)
    rw [Real.log_pow] at hh
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), cost, neg_mul, neg_le_neg_iff, mul_comm]
    exact hh

private theorem rate_eq (hd : ∀ x, ¬ D x x) (n : ℕ) :
    rate D n = Real.exp (-(cost D n / n)) := by
  rw [rate, Real.rpow_def_of_pos (Nat.cast_pos.mpr (number_pos hd n)), cost,
    neg_div, neg_neg, div_eq_mul_inv]

private theorem converges (hd : ∀ x, ¬ D x x) :
    Tendsto (rate D) atTop (𝓝 (Real.exp (-(fekete hd).lim))) := by
  exact ((fekete hd).tendsto_lim (bounded_below hd)).neg.rexp.congr
    (fun n => (rate_eq hd n).symm)

theorem tendsto_capacity_aux (hd : ∀ x, ¬ D x x) :
    Tendsto (rate D) atTop (𝓝 (spernerCapacity D)) := by
  rw [spernerCapacity, (converges hd).limUnder_eq]
  exact converges hd

theorem rate_le_aux (hd : ∀ x, ¬ D x x) {d : ℕ} (h : 0 < d) :
    rate D d ≤ spernerCapacity D := by
  rw [spernerCapacity, (converges hd).limUnder_eq, rate_eq hd, Real.exp_le_exp, neg_le_neg_iff]
  exact (fekete hd).lim_le_div (bounded_below hd) h.ne'

end

theorem alternating_aux (r : ℕ) (hr : 2 ≤ r) : 2 < spernerCapacity (mycielski r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let d := 2 * 3 ^ s
  have hd : 0 < d := by unfold d; positivity
  have hl : (2 : ℝ) ^ d < transitiveNumber (mycielski (s + 2)) d := by
    exact_mod_cast (show 2 ^ d < transitiveNumber (mycielski (s + 2)) d from finite_bound_aux s)
  apply lt_of_lt_of_le _ (rate_le_aux (loopless _) hd)
  have h := Real.rpow_lt_rpow (by positivity) hl (show 0 < (d : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h

end TruthMines.Results.AlternatingSperner
