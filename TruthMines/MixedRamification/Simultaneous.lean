module

public import TruthMines.MixedRamification.Full
public import TruthMines.MixedRamification.Comparison

/-!
# Simultaneous full periods across the odd ramification boundary

An uncountable set of parameters gives periods with no rational
orthogonal vector, in all three trace systems. The two ramified
systems have the exact rational Kuga–Satake comparison with the one
admitting a rational embedding.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem partner_period {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1 \ exceptional) :
    HasPeriod (form ℚ partner) a := by
  have e : HasPeriod (form ℚ ((1 : ℤ) • source)) a := by
    rw [one_smul]
    exact has_period ha
  apply has_period_change e (factors_source.forward 1) (direct_expansion 1 4 11)
  norm_num
  linarith [t_bounds.2]

theorem period_from_partner {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1 \ exceptional)
    {A : Sq 6} {m s k l : ℤ} (h : Factors A s k l) (hm : 0 < m) :
    HasPeriod (form ℚ (m • A)) a := by
  apply has_period_change (partner_period ha) (h.backward hm) (reverse_expansion m s l)
  push_cast
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl : 0 < (l : ℝ) := by exact_mod_cast h.pos'
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast h.large
  rw [← mul_add]
  exact mul_pos (inv_pos.mpr (mul_pos hp hl)) (by linarith [t_bounds.1])

/-- Every positive scale admits full periods on the same real arc. -/
theorem simultaneous {m : ℤ} (hm : 0 < m) :
    ¬(Set.Ioo (0 : ℝ) 1 \ exceptional).Countable ∧
    (∀ a ∈ Set.Ioo (0 : ℝ) 1 \ exceptional,
      HasPeriod (form ℚ (m • source)) a ∧ HasPeriod (form ℚ (m • twist)) a ∧
        HasPeriod (form ℚ partner) a) ∧
    Spin.Ramified 3 6 (m • source) ∧ Spin.Ramified 5 5 (m • twist) ∧
    ¬Witt.Fits ℚ (m • source) ∧ ¬Witt.Fits ℚ (m • twist) ∧
    (∃ f : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ ambient (f x) = form ℚ partner x) ∧
    Compares (form ℚ (m • source)) (form ℚ partner)
      sqrtFive (direct m 4 11) 5 auxiliary auxiliary ∧
    Compares (form ℚ (m • twist)) (form ℚ partner)
      sqrtFive (direct m 15 22) 5 auxiliary auxiliary :=
  ⟨many_parameters, fun _ ha => ⟨period_from_partner ha factors_source hm,
    period_from_partner ha factors_twist hm, partner_period ha⟩,
    Spin.ramified_source.scale hm.ne', Spin.ramified_twist.scale hm.ne',
    fun e => Witt.outside_source.1 (e.unscale hm.ne'),
    fun e => Witt.outside_twist.1 (e.unscale hm.ne'), partner_embedding, mixed_ks hm⟩

end Family

end

end TruthMines.MixedRamification
