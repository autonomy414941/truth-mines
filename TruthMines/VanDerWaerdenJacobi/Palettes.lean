module

public import TruthMines.VanDerWaerdenFiveColours.Bases

/-!
# Character blocks for the multicolour bounds

The plain blocks are from Kim, arXiv:2610.32000, §5. At lengths 27 and 28 we
also use a five-label block of period 3155. It uses the character of
order five modulo 631, subtracting the argument modulo five.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenJacobi

open VanDerWaerdenSeventeen
open VanDerWaerdenFiveColours (rows table)

/-- Subtracting the argument from the label multiplies the period by
the prime label count, provided all slopes pass the window test. -/
theorem twist_block {p h k u : ℕ} {w : ℕ → ℕ}
    (win : Windows p h h w k u) (g : Generator p u) (hh : h.Prime)
    (co : h.Coprime p) (le : h ≤ k) : Polychromatic (h*p) h k := by
  have : Fact h.Prime := ⟨hh⟩
  let m := fun a => (label h hh.pos w (a%p)).val
  let f := fun a => (m a : ZMod h) - a
  refine ⟨fun a => ⟨(f a).val, ZMod.val_lt _⟩, ?_, ?_⟩
  · intro a
    apply Fin.ext
    have e : f (a%(h*p)) = f a := by
      unfold f m
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left p h),
        ← ZMod.natCast_mod (a%(h*p)) h, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right h p),
        ZMod.natCast_mod]
    exact congrArg ZMod.val e.symm
  intro a d hd c
  suffices hit : ∃ i < k, f (a+i*d) = (c.val : ZMod h) by
    obtain ⟨i, hi, e⟩ := hit
    exact ⟨i, hi, Fin.ext ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt c.isLt))⟩
  by_cases z : d%p = 0
  · have dn : (d : ZMod h) ≠ 0 := by
      intro e
      have dh : d%h = 0 := by rw [← ZMod.val_natCast, e, ZMod.val_zero]
      exact hd (Nat.mod_eq_zero_of_dvd (co.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero dh) (Nat.dvd_of_mod_eq_zero z)))
    let i : ZMod h := (f a - c.val)/d
    have fixed : m (a+i.val*d) = m a := by
      unfold m
      rw [Nat.add_mod, Nat.mul_mod, z, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    refine ⟨i.val, Nat.lt_of_lt_of_le i.val_lt le, ?_⟩
    unfold f
    rw [fixed, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← sub_sub,
      show i * d = f a - c.val from div_mul_cancel₀ _ dn]
    exact sub_sub_cancel (f a) _
  obtain ⟨i, hi, _, bit⟩ := win.progression g a d z (d%h) (Nat.mod_lt _ hh.pos)
    ((c.val+a)%h) (Nat.mod_lt _ hh.pos)
  refine ⟨i, hi, ?_⟩
  unfold f m
  rw [label_of_bit win.unique hh.pos (Nat.mod_lt _ hh.pos) bit, ZMod.natCast_mod,
    Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul, add_assoc, add_sub_cancel_right]

private noncomputable def cubicTwenty := rows (by_elab return table 77431 3 3)

theorem cubic_twenty : Polychromatic 77431 3 20 :=
  plain (check_sound (p := 77431) (g := 3) (n := 17) (w := cubicTwenty)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quarticTwenty := rows (by_elab return table 2789 4 2)

theorem quartic_twenty : Polychromatic 2789 4 20 :=
  plain (check_sound (p := 2789) (g := 2) (n := 12) (w := quarticTwenty)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quinticTwenty := rows (by_elab return table 631 5 3)

theorem quintic_twenty : Polychromatic 631 5 20 :=
  plain (check_sound (p := 631) (g := 3) (n := 10) (w := quinticTwenty)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def cubicTwentyFour := rows (by_elab return table 246187 3 2)

theorem cubic_twenty_four : Polychromatic 246187 3 24 :=
  plain (check_sound (p := 246187) (g := 2) (n := 18) (w := cubicTwentyFour)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quarticTwentyFour := rows (by_elab return table 11093 4 2)

theorem quartic_twenty_four : Polychromatic 11093 4 24 :=
  plain (check_sound (p := 11093) (g := 2) (n := 14) (w := quarticTwentyFour)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quinticTwentyFour := rows (by_elab return table 701 5 2)

theorem quintic_twenty_four : Polychromatic 701 5 24 :=
  plain (check_sound (p := 701) (g := 2) (n := 10) (w := quinticTwentyFour)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def cubicTwentyEight := rows (by_elab return table 1376317 3 11)

theorem cubic_twenty_eight : Polychromatic 1376317 3 28 :=
  plain (check_sound (p := 1376317) (g := 11) (n := 21) (w := cubicTwentyEight)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

private noncomputable def quarticTwentyEight := rows (by_elab return table 37049 4 6)

theorem quartic_twenty_eight : Polychromatic 37049 4 28 :=
  plain (check_sound (p := 37049) (g := 6) (n := 16) (w := quarticTwentyEight)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

theorem quintic_twenty_seven : Polychromatic 3155 5 27 :=
  twist_block (check_sound (p := 631) (g := 3) (n := 10) (w := quinticTwenty)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)

private noncomputable def sexticTwentySeven := rows (by_elab return table 1447 6 3)

theorem sextic_twenty_seven : Polychromatic 1447 6 27 :=
  plain (check_sound (p := 1447) (g := 3) (n := 11) (w := sexticTwentySeven)
    (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

end TruthMines.VanDerWaerdenJacobi
