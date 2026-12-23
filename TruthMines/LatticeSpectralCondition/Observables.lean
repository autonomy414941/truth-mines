module

public import TruthMines.LatticeSpectralCondition.Field

/-!
# The joint spectrum of local observables
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {α : Type*} {G : Field α} {D E : Frame}

namespace Reflection

/-- Move any fixed insertion into both positive sides. We can choose different
left and right insertions on the new slice. The cost is a fixed time pad b
on the original slice, independent of all subsequent displacements. -/
theorem recenter (R : Reflection G D) (S : Reflection G E)
    (hpad : ∀ l : ℕ, ∃ (b : ℕ) (a : Fin 3 → ℤ),
      D.along b 0 = E.along l a + E.along l 0) (x : R.future) :
    ∃ (b : ℕ) (y z : S.future), ∀ d : Offset,
      G.pair (R.reflect x) (G.shift (D.along b 0 + d) x) =
        G.pair (S.reflect y) (G.shift d z) := by
  obtain ⟨j, hj⟩ := S.localize (S.reflect (R.reflect x))
  obtain ⟨k, hk⟩ := S.localize x
  let l := max j k
  obtain ⟨b, a, ha⟩ := hpad l
  have hz : G.shift (E.along l a) x ∈ S.future := by
    have h := S.stable 0 a _ (hk l (le_max_right _ _))
    rwa [G.shift_shift, ← E.add, zero_add, add_zero] at h
  refine ⟨b, ⟨_, hj l (le_max_left _ _)⟩, ⟨_, hz⟩, fun d => ?_⟩
  simp only [S.mirror, S.involution _, G.shift_shift, G.stationary, E.zero, ha]
  congr 2
  abel

theorem change (R : Reflection G D) (S : Reflection G E) (i : Fin 3) (r : ℕ)
    (hpad : ∀ l : ℕ, ∃ (b : ℕ) (a : Fin 3 → ℤ),
      D.along b 0 = E.along l a + E.along l 0)
    (hsteps : ∀ n j a, D.along (n+j) (erase i a + n • axis i + -(j • axis i)) =
      E.along (r*n) (erase i a + (r*j) • axis i)) :
    Kernel.ChangeOfSlice i r R.correlation S.correlation := by
  intro x
  obtain ⟨b, y, z, he⟩ := R.recenter S hpad x
  refine ⟨b, y, z, fun n j a => ?_⟩
  unfold correlation
  rw [← he, ← hsteps, ← D.add, zero_add]

theorem pair (R : Reflection G ordinary) {i : Fin 3} (S : Reflection G (diagonal i)) :
    SlicePair i R.rp.jointSupport S.rp.jointSupport := by
  apply Kernel.slice_pair
  · refine R.change S i 1 ?_ ?_
    · intro l
      refine ⟨4*l, (2*l) • axis i, ?_⟩
      apply Prod.ext
      · simp [ordinary, diagonal, tilt, axis]; ring
      · funext j
        by_cases h : j = i
        · subst j; simp [ordinary, diagonal, tilt, axis]; ring
        · simp [ordinary, diagonal, tilt, axis, h, Pi.single_eq_of_ne]
    · intro n j a
      rw [one_mul, one_mul]
      exact (tilt_forward i n j a).symm
  · refine S.change R i 2 ?_ (tilt_backward i)
    intro l
    refine ⟨2*l, (2*l) • axis i, ?_⟩
    apply Prod.ext
    · simp [ordinary, diagonal, tilt]; ring
    · funext j
      by_cases h : j = i
      · subst j; simp [ordinary, diagonal, tilt, axis]
      · simp [ordinary, diagonal, tilt, axis, h, Pi.single_eq_of_ne]

/-- Fixed-lattice energy-momentum constraint, simultaneous for a family of
local observables. The sector may have any nonnegative lower energy m in
the variable tanh(E/2), in particular zero. -/
theorem spectral_condition (R : Reflection G ordinary) (A : Finset (Fin 3))
    (hr : ∀ i ∈ A, Nonempty (Reflection G (diagonal i)))
    {m : ℝ} (hm : 0 ≤ m) (hR : ∀ p ∈ R.rp.jointSupport, m ≤ halfEnergy p.1.val)
    {p : SpectralBox} (hp : p ∈ R.rp.jointSupport) :
    (∀ i ∈ A, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (halfEnergy p.1.val ≤ 1/8 →
      (1 - 5 * halfEnergy p.1.val ^ 2)^A.card *
        (4*m^2 + ∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤ 4 * halfEnergy p.1.val ^ 2) := by
  have h (i : Fin 3) (hi : i ∈ A) := R.pair (hr i hi).some
  exact ⟨fun i hi => (h i hi).component hp,
    lattice_mass_shell A (fun i hi => ⟨_, h i hi⟩) hm hR hp⟩

end Reflection

end TruthMines.LatticeSpectralCondition
