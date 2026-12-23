module

public import TruthMines.OddRamifiedKugaSatake.Clifford
public import TruthMines.OddRamifiedKugaSatake.Division

/-!
# Ramification in the even Clifford algebra of the untwisted form

The parameter `u` is a rational number with a simple pole at an odd
prime for which 2 is a nonsquare. The conclusion concerns the actual
even subalgebra after passing to the local field. It exhibits the two
matrix factors and proves that their quaternion coefficients are
division algebras.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

variable {K : Type*} [Field K]

/-- This is the norm of `1 + u√2`. -/
def disc (u : K) := 1 - 2 * u ^ 2

/-- The six-dimensional trace form in diagonal coordinates with a
distinguished vector of negative unit norm. -/
abbrev source (u : K) := six (2 * (1 + u)) (-2 * disc u / (1 + u))

variable {p : ℕ} [Fact p.Prime]

theorem splitting_parameter (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]}
    (hu : ‖u‖ = (p : ℝ)) :
    (2 * (1 + u) ≠ 0) ∧ ∃ t : ℚ_[p], t ≠ 0 ∧
      2 * (2 * (1 + u)) * t ^ 2 = -2 * disc u / (1 + u) := by
  have hb := Local.norm_parameter hp hu
  have hpos := Local.p_gt_one p
  have h₁ : 1 < ‖u‖ := by rwa [hu]
  have hb' : 2 * (1 + u) ≠ 0 := ne_zero_of_norm_ne_zero
    (by rw [hb]; exact ne_of_gt (zero_lt_one.trans hpos))
  have he : (1 + u) ≠ 0 := right_ne_zero_of_mul hb'
  obtain ⟨y, hy⟩ := Local.square_discriminant hp h₁
  have hy' : y ≠ 0 := by
    intro h
    have e : 1 = 2 * u ^ 2 := by
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_left (by norm_num))
    have en := congrArg (fun r : ℚ_[p] => ‖r‖) e
    rw [norm_one, norm_mul, Local.norm_two hp, one_mul, norm_pow] at en
    exact (one_lt_pow₀ h₁ (by decide : 2 ≠ 0)).ne en
  let t := y / (2 * (1 + u))
  have ht : t ≠ 0 := div_ne_zero hy' hb'
  have eq : 2 * (2 * (1 + u)) * t ^ 2 = -2 * disc u / (1 + u) := by
    unfold t disc
    rw [div_pow, hy]
    field_simp
  exact ⟨hb', t, ht, eq⟩

/-- At a simple pole of u the two central characters separate over
the local field, and both corresponding simple algebras have a
division quaternion coefficient algebra. -/
theorem ramification (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]} (hu : ‖u‖ = (p : ℝ)) :
    Nonempty (CliffordAlgebra.even (source u) ≃ₐ[ℚ_[p]]
      Block (2 * (1 + u)) × Block (2 * (1 + u))) ∧
    (∀ x : D (2 * (1 + u)), x ≠ 0 → IsUnit x) := by
  obtain ⟨hb', t, ht, eq⟩ := splitting_parameter hp hu
  refine ⟨?_, Local.quaternion_division hp (Local.norm_parameter hp hu)⟩
  exact ⟨splitCentre eq hb' ht⟩

theorem ramification_rat (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ}
    (hu : padicValRat p u = -1) :
    Nonempty (CliffordAlgebra.even (source (u : ℚ_[p])) ≃ₐ[ℚ_[p]]
      Block (2 * (1 + (u : ℚ_[p]))) × Block (2 * (1 + (u : ℚ_[p])))) ∧
    (∀ x : D (2 * (1 + (u : ℚ_[p]))), x ≠ 0 → IsUnit x) :=
  ramification hp (Local.norm_of_pole ((Padic.valuation_ratCast _).trans hu))

end Spin

end TruthMines.OddRamifiedKugaSatake
