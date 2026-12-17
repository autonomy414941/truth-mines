module

public import TruthMines.SpinResonance.Hamiltonian

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

/-- Local down-spin projection. -/
def occupancy (i : Sites N) : Op N := diagonal fun s => if i ∈ s then 1 else 0

@[simp] theorem occupancy_value (i : Sites N) (u : Spin N) (s : Config N) :
    occupancy i u s = if i ∈ s then u s else 0 := by
  by_cases h : i ∈ s <;> simp [occupancy,h]

theorem occupancy_idem (i : Sites N) (u : Spin N) :
    occupancy i (occupancy i u) = occupancy i u := by
  apply PiLp.ext
  intro s
  by_cases h : i ∈ s <;> simp [h]

theorem update_action (w : Sites N → ℝ) (i : Sites N) (t : ℝ) (u : Spin N) :
    xxz (Function.update w i t) u = xxz w u + (t - w i) • occupancy i u := by
  rw [xxz_action, xxz_action, add_right_comm _ _ ((t - w i) • occupancy i u)]
  congr 1
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply, diagonal_apply, diagonal_apply, PiLp.smul_apply, occupancy_value]
  by_cases hi : i ∈ s
  · have he : (∑ j ∈ s, Function.update w i t j) = (∑ j ∈ s, w j) + (t - w i) := by
      rw [Finset.sum_update_of_mem hi, ← Finset.add_sum_erase _ w hi,
        Finset.sdiff_singleton_eq_erase]
      ring
    simp only [hi, ↓reduceIte, he]
    module
  · have he : (∑ j ∈ s, Function.update w i t j) = (∑ j ∈ s, w j) :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _
    simp [he,hi]

theorem occupation_orthogonal {w : Sites N → ℝ} {i : Sites N} {t r : ℝ} (h : t ≠ r)
    {u v : Spin N} (hu : xxz (Function.update w i t) u = (-2 : ℝ) • u)
    (hv : xxz (Function.update w i r) v = (-2 : ℝ) • v) :
    ⟪occupancy i u, occupancy i v⟫ = 0 := by
  have ha : SymmetricOp (occupancy i) := diagonal_symm _
  rw [ha, occupancy_idem]
  rw [update_action] at hu hv
  have he := congrArg (fun z => ⟪z,v⟫) hu
  have he' := congrArg (fun z => ⟪u,z⟫) hv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    xxz_symm w u v, ha u v] at he he'
  apply (mul_eq_zero.mp (show (t-r) * ⟪u,occupancy i v⟫ = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr h

/-- On each bounded set the witness projects to a closed set of fields. -/
def collision (i : Sites N) (k : ℕ) : Set (Sites N → ℝ) :=
  {w | ∃ u : Spin N, ‖u‖ ≤ k ∧ ‖occupancy i u‖ = 1 ∧ xxz w u = (-2 : ℝ) • u}

theorem collision_finite (i : Sites N) (k : ℕ) (w : Sites N → ℝ) :
    {t | Function.update w i t ∈ collision i k}.Finite := by
  let A := {t | Function.update w i t ∈ collision i k}
  have hw (t : A) : ∃ u : Spin N, ‖occupancy i u‖ = 1 ∧
      xxz (Function.update w i t.val) u = (-2 : ℝ) • u := by
    obtain ⟨u,_,hu⟩ := t.property
    exact ⟨u,hu⟩
  choose v hv he using hw
  have ho : Orthonormal ℝ (fun t => occupancy i (v t)) := by
    refine ⟨hv, fun t r h => ?_⟩
    exact occupation_orthogonal (fun he' => h (Subtype.ext he')) (he t) (he r)
  exact Set.finite_coe_iff.mp ho.linearIndependent.finite

end TruthMines.SpinResonance
