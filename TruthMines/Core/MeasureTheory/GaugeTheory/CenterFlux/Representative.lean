module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Electric

/-!
# An electric sector does not depend on its winding-axis coordinate

Multiplying separation-direction links on one slice by the central sign moves
the coclosed plaquette stack by one winding-axis step. Iteration on the actual
cyclic period puts the stack at zero even if the winding period is one.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

variable {L : Fin 4 → ℕ}

/-- Separation-direction links moving a stack in its winding direction. -/
def crossSeam (d : Fin 4) (v : ZMod (L d)) (e : Link4D L) : Bool :=
  decide (e.2 = 0 ∧ e.1 0 = 0 ∧ e.1 d = v + 1)

/-- The two neighboring winding-coordinate stacks are the boundary of the cross seam. -/
theorem crossSeam_boundary (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d))
    (p : Plaquette4D L) :
    boundarySign (crossSeam d v) p = (stack d (v + 1) 0 p ^^ stack d v 0 p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  by_cases hμ : μ = 0
  · subst μ
    by_cases hν : ν = d
    · subst ν
      simp [boundarySign, crossSeam, stack, hd, shiftSite, Function.update_of_ne hd.symm]
    · simp [boundarySign, crossSeam, stack, hν0, hν, shiftSite,
        Function.update_of_ne hν0.symm, Function.update_of_ne (Ne.symm hν)]
  · simp [boundarySign, crossSeam, stack, hμ, hν0]

variable [∀ μ, NeZero (L μ)]

private theorem partition_stack_succ (β : ℝ) (d : Fin 4) (hd : d ≠ 0)
    (v : ZMod (L d)) :
    twistedPartition β (stack d (v+1) 0) = twistedPartition β (stack d v 0) := by
  have hs (p : Plaquette4D L) :
      (stack d v 0 p ^^ boundarySign (crossSeam d v) p) = stack d (v+1) 0 p := by
    rw [crossSeam_boundary d hd]
    cases stack d v 0 p <;> cases stack d (v+1) 0 p <;> rfl
  simpa only [hs] using twistedPartition_coboundary β (stack d v 0) (crossSeam d v)

/-- Every winding-axis representative of the coclosed twist defines the same electric flux. -/
theorem electricFlux_eq_zero_sheet (β : ℝ) (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) :
    electricFlux β d v = electricFlux (L := L) β d 0 := by
  have h (n : ℕ) : twistedPartition β (stack d (n : ZMod (L d)) 0) =
      twistedPartition (L := L) β (stack d 0 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, partition_stack_succ β d hd]
      exact ih
  unfold electricFlux
  rw [← ZMod.natCast_zmod_val v, h v.val]

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
