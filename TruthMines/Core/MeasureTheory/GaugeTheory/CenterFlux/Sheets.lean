module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Insertion

/-!
# Two adjacent parallel vortex sheets on the Wilson torus

The link change is carried at zero separation coordinate on the plane cut by
a winding line. Its cellular coboundary is the pair of neighboring stacks
of separation–winding plaquettes. Both remaining coordinates are unrestricted.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory

variable {L : Fin 4 → ℕ}

/-- Complete coclosed stack of (axis 0, winding axis `d`) plaquettes based at the specified two coordinates. -/
def stack (d : Fin 4) (v : ZMod (L d)) (a : ZMod (L 0)) (p : Plaquette4D L) : Bool :=
  decide (p.1.2.1 = 0 ∧ p.1.2.2 = d ∧ p.1.1 0 = a ∧ p.1.1 d = v)

/-- Winding-direction links in a single transverse slice of a translated center stack. -/
def seamAt (d : Fin 4) (v : ZMod (L d)) (a : ZMod (L 0)) (e : Link4D L) : Bool :=
  decide (e.2 = d ∧ e.1 0 = a ∧ e.1 d = v)

/-- The link change between the stack at `0` and the stack at `-1`. -/
def seam (d : Fin 4) (v : ZMod (L d)) (e : Link4D L) : Bool :=
  decide (e.2 = d ∧ e.1 0 = 0 ∧ e.1 d = v)

theorem stack_reflect (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (p : Plaquette4D L) :
    stack d v 0 (reflectPlaquette p) = stack d v (-1) p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst μ
    have h0 : -x 0 - 1 = 0 ↔ x 0 = -1 := by constructor <;> intro h <;> linear_combination -h
    simp [stack, reflectPlaquette, siteReflectShift, Function.update_of_ne hd, h0]
  · simp [stack, reflectPlaquette, hμ]

/-- The boundary of a translated seam is the pair of adjacent stacks. -/
theorem seamAt_boundary (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (a : ZMod (L 0)) (p : Plaquette4D L) :
    boundarySign (seamAt d v a) p = (stack d v a p ^^ stack d v (a-1) p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hd' : (0 : Fin 4) ≠ d := hd.symm
  have hνμ : ν ≠ μ := ne_of_gt hlt
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  by_cases hμ : μ = 0
  · subst μ
    by_cases hν : ν = d
    · subst ν
      have hz : x 0 + 1 = a ↔ x 0 = a-1 := by constructor <;> intro h <;> linear_combination h
      simp [boundarySign, seamAt, stack, shiftSite, Function.update_of_ne hd,
        hd', hz, Bool.xor_comm]
    · simp [boundarySign, seamAt, stack, hd', hν]
  · by_cases hμd : μ = d
    · subst μ
      simp [boundarySign, seamAt, stack, shiftSite, hμ, hνμ,
        Function.update_of_ne hν0.symm, Function.update_of_ne hνμ.symm]
    · by_cases hν : ν = d
      · subst ν
        simp [boundarySign, seamAt, stack, shiftSite, hμ, hμd,
          Function.update_of_ne (Ne.symm hμ), Function.update_of_ne hνμ]
      · simp [boundarySign, seamAt, stack, hμ, hμd, hν]

theorem seam_boundary (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (p : Plaquette4D L) :
    boundarySign (seam d v) p = (stack d v 0 p ^^ stack d v (-1) p) := by
  have he : seam (L := L) d v = seamAt d v 0 := by funext e; rfl
  rw [he]
  simpa only [zero_sub] using (seamAt_boundary (L := L) d hd v 0 p)

/-- A seam exchanges the neighboring twist representatives in one change of variables. -/
theorem seam_moves_stack (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (p : Plaquette4D L) :
    (stack d v 0 p ^^ boundarySign (seam d v) p) = stack d v (-1) p := by
  rw [seam_boundary d hd]
  cases stack d v 0 p <;> cases stack d v (-1) p <;> rfl

variable [∀ μ, NeZero (L μ)]

theorem partition_stack_eq (β : ℝ) (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) :
    twistedPartition β (stack d v (-1)) = twistedPartition β (stack d v 0) := by
  simpa only [seam_moves_stack d hd] using
    twistedPartition_coboundary β (stack d v 0) (seam d v)

theorem partition_stack_pair (β : ℝ) (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) :
    twistedPartition β (fun p => stack d v 0 p ^^ stack d v (-1) p) = partitionFunction 2 L β := by
  simpa only [Bool.false_xor, seam_boundary d hd, twistedPartition_false] using
    twistedPartition_coboundary β (fun _ => false) (seam d v)

/-- Closed-half locality is a property of the insertion, not of its numerator and
denominator as separate functions of the gauge configuration. -/
theorem insertion_stack_local {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (U V : GaugeConfig 2 L)
    (he : ∀ e, IsClosedPosHalfLink M e → U e = V e) :
    insertion β (stack d v 0) U = insertion β (stack d v 0) V := by
  simp only [insertion_eq_exp]
  congr 2
  apply Finset.sum_congr rfl
  rintro ⟨⟨x, μ, ν⟩, hμν⟩ _
  split_ifs with h
  · have H : μ = 0 ∧ ν = d ∧ x 0 = 0 ∧ x d = v := of_decide_eq_true h
    obtain ⟨hμ, hν, h0, _⟩ := H
    subst μ; subst ν
    have hM : 0 < M := by have := NeZero.pos (L 0); omega
    have h1 : 1 < L 0 := by omega
    have hx : ((shiftSite x 0) 0).val = 1 := by
      simpa [h0] using val_shiftSite_self_of_lt (x := x) (μ := 0) (by simpa [h0] using h1)
    have a := he (x,0) (by simp [IsClosedPosHalfLink, h0, hM])
    have b := he (shiftSite x 0,d) (by simpa [IsClosedPosHalfLink, hd, hx] using (by omega : 1 ≤ M))
    have c := he (shiftSite x d,0) (by simp [IsClosedPosHalfLink, shiftSite,
      Function.update_of_ne hd.symm, h0, hM])
    have e := he (x,d) (by simp [IsClosedPosHalfLink, hd, h0])
    simp only [plaquetteHolonomy, a, b, c, e]
  · rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
