module

public import TruthMines.OddRotation.BaseChange
public import TruthMines.OddRotation.Ordinary

/-!
# A common positive rational class at every ternary endpoint
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E]
variable {σ τ : E →ₐ[ℚ] ℝ} {a : Quad E}

/-- Approximate a nonzero point on the first axis by a single field
element, simultaneously for two trace forms. -/
theorem first_axis (hne : σ ≠ τ) {p q u v : ℝ} (hp : 0 < p) (hu : 0 < u) :
    ∃ z : E, 0 < p * σ z ^ 2 + q * τ z ^ 2 ∧ 0 < u * σ z ^ 2 + v * τ z ^ 2 := by
  obtain ⟨w, hw⟩ := separate_places hne
  let U (c d : ℝ) := {r : ℝ | 0 < c * (σ w + r) ^ 2 + d * (τ w + r) ^ 2}
  have op (c d : ℝ) : IsOpen (U c d) := isOpen_lt continuous_const
    ((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).add
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2)))
  have mem {c : ℝ} (hc : 0 < c) (d : ℝ) : -τ w ∈ U c d := by
    simp only [U, Set.mem_ofPred_eq, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
  obtain ⟨r, h₁, h₂⟩ := Rat.denseRange_cast.exists_mem_open ((op p q).inter (op u v))
    ⟨_, mem hp q, mem hu v⟩
  refine ⟨w + algebraMap ℚ E r, ?_⟩
  rw [map_add, map_add, σ.commutes, τ.commutes]
  exact ⟨h₁, h₂⟩

def extraPoint (z : E) : Quad E := ![0, 0, z, 0]

omit [CharZero E] in
theorem extra_diagonal (a : Quad E) (z : E) :
    diagonal a (extraPoint z) (extraPoint z) = a 2 * z ^ 2 := by
  simp [diagonal, extraPoint, sq, mul_assoc]

theorem extra_annihilates (σ τ : E →ₐ[ℚ] ℝ) (a : Quad E) (z : E)
    (p q : ℝ) {v : V} (hv : v ∈ ternary) :
    realForm p q (realPoint σ τ a (extraPoint z)) (active v) = 0 := by
  have h₂ : v 2 = 0 := hv
  rw [test_trace]
  simp [rationalTest, atPlace, extraPoint, h₂]

theorem common_positive [FiniteDimensional ℚ E] (hd : finrank ℚ E = 2)
    (hne : σ ≠ τ) (hs : signature σ τ a) {b : E} (hb : 0 < σ b) :
    ∃ x : Quad E, 0 < Algebra.trace ℚ E (diagonal a x x) ∧
      0 < Algebra.trace ℚ E (b * diagonal a x x) ∧
      ∀ p q : ℝ, ∀ v ∈ ternary, realForm p q (realPoint σ τ a x) (active v) = 0 := by
  obtain ⟨z, hz, hz'⟩ := first_axis hne (q := τ (a 2)) (v := τ b * τ (a 2))
    hs.2.2.1 (mul_pos hb hs.2.2.1)
  refine ⟨extraPoint z, ?_, ?_, fun p q _ => extra_annihilates σ τ a z p q⟩
  · have h : 0 < algebraMap ℚ ℝ (Algebra.trace ℚ E (diagonal a (extraPoint z) (extraPoint z))) := by
      rw [extra_diagonal, trace_real hd hne, map_mul, map_mul, map_pow, map_pow]
      exact hz
    rw [Algebra.algebraMap_eq_smul_one] at h
    simpa [Rat.smul_def] using h
  · have h : 0 < algebraMap ℚ ℝ
        (Algebra.trace ℚ E (b * diagonal a (extraPoint z) (extraPoint z))) := by
      rw [extra_diagonal, ← mul_assoc, trace_real hd hne]
      simpa only [map_mul, map_pow] using hz'
    rw [Algebra.algebraMap_eq_smul_one] at h
    simpa [Rat.smul_def] using h

end

end TruthMines.OddRotation
