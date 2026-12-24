module

public import TruthMines.MixedRamification.Frame

/-!
# Avoiding rational (1,1) vectors

On a transverse real arc every rational vector cuts out at most one
parameter, unless it is orthogonal to all three axes at the real place,
which is impossible for a nonzero vector.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem coeff_zero {x y : Six} (e : coefficient x y = 0) :
    Q.polarBilin x y = 0 ∧ Q.polarBilin (sqrtFive x) y = 0 := by
  have h : Irrational t := by
    simpa only [t, Nat.cast_ofNat] using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  unfold coefficient at e
  have hx : Q.polarBilin x y = 0 := by
    by_contra hx
    apply h.ne_rat (- Q.polarBilin (sqrtFive x) y / Q.polarBilin x y)
    rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr hx)]
    exact eq_neg_of_add_eq_zero_left e
  simp only [hx, Rat.cast_zero, mul_zero, zero_add] at e
  exact ⟨hx, Rat.cast_eq_zero.mp e⟩

theorem total {w : Six} (h₀ : coefficient axis w = 0) (h₁ : coefficient row w = 0)
    (h₂ : coefficient column w = 0) : w = 0 := by
  obtain ⟨a,b⟩ := coeff_zero h₀
  obtain ⟨c,d⟩ := coeff_zero h₁
  obtain ⟨e,f⟩ := coeff_zero h₂
  rw [(axis_pair w).1] at a
  rw [(axis_pair w).2] at b
  rw [(row_pair w).1] at c
  rw [(row_pair w).2] at d
  rw [(column_pair w).1] at e
  rw [(column_pair w).2] at f
  funext i
  change w i = 0
  fin_cases i
  · change w 0 = 0
    linarith only [a,b,c,d,e,f]
  · change w 1 = 0
    linarith only [a,b,c,d,e,f]
  · change w 2 = 0
    linarith only [a,b,c,d,e,f]
  · change w 3 = 0
    linarith only [a,b,c,d,e,f]
  · change w 4 = 0
    linarith only [a,b,c,d,e,f]
  · change w 5 = 0
    linarith only [a,b,c,d,e,f]

def moving (a : ℝ) := project row + a • project axis

def exceptional : Set ℝ := Set.range (fun w : Six => -coefficient row w / coefficient axis w)

theorem many_parameters : ¬(Set.Ioo (0 : ℝ) 1 \ exceptional).Countable := by
  intro h
  have hc : exceptional.Countable := Set.countable_range _
  have hc' : (Set.Ioo (0 : ℝ) 1).Countable := (h.union hc).mono (by
    intro a ha
    by_cases he : a ∈ exceptional
    · exact Or.inr he
    · exact Or.inl ⟨ha, he⟩)
  exact (not_le.mpr zero_lt_one) (Cardinal.Real.Ioo_countable_iff.mp hc')

theorem no_rational_orthogonal {a : ℝ} (h : a ∉ exceptional) {w : Six}
    (hx : (Q.baseChange ℝ).polarBilin (moving a) (1 ⊗ₜ[ℚ] w) = 0)
    (hy : (Q.baseChange ℝ).polarBilin (project column) (1 ⊗ₜ[ℚ] w) = 0) : w = 0 := by
  rw [moving, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    polar_rational, polar_rational] at hx
  rw [polar_rational] at hy
  have hz : coefficient axis w = 0 := by
    by_contra he
    apply h
    refine ⟨w, ?_⟩
    exact (div_eq_iff he).mpr (by linarith)
  rw [hz, mul_zero, add_zero] at hx
  exact total hz hx hy

end Family

end

end TruthMines.MixedRamification
