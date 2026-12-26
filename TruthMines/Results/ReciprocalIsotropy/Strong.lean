module

public import TruthMines.Results.ReciprocalIsotropy.Spread

/-!
# Quantitative weighted strong polarization

The product of the two deviations has an intrinsic lower bound in
terms of the rank-two flats. This also forces a one-sided deficit of
first order in the size of the forces near a balanced configuration.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E)

lemma height_of_critical {x : E} (h : A.Critical x) : A.height x = 1 := by
  rw [height, h.2.2, h.1, one_pow, inv_one]

variable [Nonempty ι] [FiniteDimensional ℝ E]

/-- Sharp two-sided strengthening of weighted strong polarization.
Both points are logarithmic critical directions. -/
theorem strong_polarization :
    ∃ x y : E, A.Critical x ∧ A.Critical y ∧
      A.potential x ≤ 1 ∧ 1 ≤ A.potential y ∧
      4 * A.imbalance ≤ (1 - A.potential x) * (A.potential y - 1) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨x, y, hx, hy, hx', hy', he⟩ := A.critical_spread A.gramOff_symm A.gramOff_self
  simp only [A.interaction_gramOff hx.2.1, A.interaction_gramOff hy.2.1,
    A.height_of_critical hx, A.height_of_critical hy, mul_one, sub_nonneg,
    sub_nonpos, neg_sub] at hx' hy' he
  exact ⟨x, y, hx, hy, hx', hy', he⟩

/-- A quantitative deficit involving only the weights and planar forces.
The estimate improves on the threshold one for 0 < 2√Λ < m. -/
theorem strong_deficit {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ A.w i) :
    ∃ x : E, A.Critical x ∧ A.potential x ≤ 1 - max 0
      (2 * √A.imbalance * (m - 2 * √A.imbalance)) := by
  obtain ⟨x, y, hx, hy, hx', hy', he⟩ := A.strong_polarization
  refine ⟨x, hx, le_sub_comm.mpr (max_le (sub_nonneg.mpr hx') ?_)⟩
  let r := 2 * √A.imbalance
  have hr : r ^ 2 = 4 * A.imbalance := by
    unfold r
    rw [mul_pow, sq_sqrt A.imbalance_nonneg]
    ring
  rw [← hr] at he
  have hby := A.relative_error hm hw hy.2.1
  rw [A.height_of_critical hy, mul_one, abs_of_nonpos (sub_nonpos.mpr hy'), neg_sub,
    div_mul_eq_mul_div, le_div_iff₀ hm] at hby
  change (A.potential y - 1) * m ≤ r * A.potential y at hby
  change r * (m - r) ≤ _
  rcases le_or_gt m r with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (hm.le.trans h) (sub_nonpos.mpr h)).trans
      (sub_nonneg.mpr hx')
  by_cases hr0 : r = 0
  · simpa [hr0] using sub_nonneg.mpr hx'
  have hrp : 0 < r := lt_of_le_of_ne (by unfold r; positivity) (Ne.symm hr0)
  apply le_of_mul_le_mul_left _ hrp
  calc
    _ = r ^ 2 * (m - r) := by ring
    _ ≤ (1 - A.potential x) * (A.potential y - 1) * (m - r) :=
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h.le)
    _ ≤ r * (1 - A.potential x) := by
      rw [mul_assoc, mul_comm r]
      exact mul_le_mul_of_nonneg_left (by linarith only [hby]) (sub_nonneg.mpr hx')

/-- Equality in the minimum problem is characterized by the vanishing
of every planar force, including in the presence of linear dependencies. -/
theorem strong_equality :
    (∀ x : E, ‖x‖ = 1 → A.Regular x → 1 ≤ A.potential x) ↔
      ∀ B ∈ A.flats, ∀ i ∈ B, A.force A.gramOff B i = 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← A.defect_zero_iff]
  change _ ↔ A.imbalance = 0
  constructor
  · intro h
    obtain ⟨x, y, hx, _, hx', _, he⟩ := A.strong_polarization
    rw [le_antisymm hx' (h x hx.1 hx.2.1), sub_self, zero_mul] at he
    linarith [A.imbalance_nonneg]
  · intro h x hu hx
    rw [A.imbalance_zero_iff.mp h x hx]
    have hb := A.height_bound hx
    rw [hu, one_pow, height] at hb
    exact (inv_le_one₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (A.field_ne hx)))).mp hb

end TruthMines.ReciprocalIsotropy.Arrangement
