module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Representative

/-!
# Moving a center sheet simultaneously in its two normal directions

The result produces actual link signs, not only an equality of partition
functions. They may consequently be restricted to the occupied links of
one component in a plaquette expansion.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem xorInterleave (a b c d e f g h : Bool) :
    ((((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) ^^ (g ^^ h)) =
      ((((a ^^ c) ^^ e) ^^ g) ^^ (((b ^^ d) ^^ f) ^^ h)) := by decide +revert

omit [∀ μ, NeZero (L μ)] in
private theorem boundary_xor (s t : Link4D L → Bool) (p : Plaquette4D L) :
    boundarySign (fun e => s e ^^ t e) p = (boundarySign s p ^^ boundarySign t p) := by
  exact xorInterleave _ _ _ _ _ _ _ _

omit [∀ μ, NeZero (L μ)] in
private theorem patch {x y z : Plaquette4D L → Bool} (s t : Link4D L → Bool)
    (hx : ∀ p, boundarySign s p = (x p ^^ y p))
    (hy : ∀ p, boundarySign t p = (y p ^^ z p)) :
    ∀ p, boundarySign (fun e => s e ^^ t e) p = (x p ^^ z p) := by
  intro p
  rw [boundary_xor, hx, hy]
  cases x p <;> cases y p <;> cases z p <;> rfl

/-- The canonical sheet and any translated sheet differ by an actual
link coboundary. Winding periods equal to one are included. -/
theorem stack_coboundary (d : Fin 4) (hd : d ≠ 0)
    (v : ZMod (L d)) (a : ZMod (L 0)) :
    ∃ s : Link4D L → Bool, ∀ p,
      boundarySign s p = (stack d v a p ^^ stack d 0 0 p) := by
  have wz (n : ℕ) : ∃ s : Link4D L → Bool, ∀ p,
      boundarySign s p = (stack d (n : ZMod (L d)) 0 p ^^ stack d 0 0 p) := by
    induction n with
    | zero => exact ⟨fun _ => false, fun p => by simp [boundarySign]⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨fun e => crossSeam d (n : ZMod (L d)) e ^^ t e, ?_⟩
      simpa only [Nat.cast_succ] using (patch (crossSeam (L := L) d n) t (crossSeam_boundary d hd n) ht)
  have atzero : ∃ s : Link4D L → Bool, ∀ p,
      boundarySign s p = (stack d v 0 p ^^ stack d 0 0 p) := by
    simpa only [ZMod.natCast_zmod_val] using wz v.val
  have tm (n : ℕ) : ∃ s : Link4D L → Bool, ∀ p,
      boundarySign s p = (stack d v (n : ZMod (L 0)) p ^^ stack d 0 0 p) := by
    induction n with
    | zero => simpa using atzero
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have hs (p : Plaquette4D L) :
          boundarySign (seamAt d v ((n : ZMod (L 0))+1)) p =
            (stack d v ((n : ZMod (L 0))+1) p ^^ stack d v n p) := by
        simpa using seamAt_boundary d hd v ((n : ZMod (L 0))+1) p
      refine ⟨fun e => seamAt d v ((n : ZMod (L 0))+1) e ^^ t e, ?_⟩
      simpa only [Nat.cast_succ] using (patch (seamAt d v ((n : ZMod (L 0))+1)) t hs ht)
  simpa only [ZMod.natCast_zmod_val] using tm a.val

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
