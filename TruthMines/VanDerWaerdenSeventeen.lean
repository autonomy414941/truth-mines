module

public import TruthMines.VanDerWaerdenSeventeen.Blocks
public import TruthMines.VanDerWaerdenSeventeen.Threshold

/-!
# Four lower bounds for van der Waerden numbers of length seventeen

Here `W(r,k)` uses colours first. The strict lower bounds on `W(r,17)`
are lengths of explicit avoiding colourings.

| r | Kim, Tables 1–3 | This construction |
|---|------------------:|------------------:|
| 3 | 322418152373 | 773497340367 |
| 4 | 419466016237273 | 1006320039817467 |
| 5 | 25587426990473653 | 61385522428865487 |
| 6 | 2914869346832810077 | 16776361383796992357 |

The middle column expands the products in Seonbin Kim,
[arXiv:2610.32000v1](https://arxiv.org/abs/2610.32000v1), §5. We retain
the binary base length 46397777 and the factors 1301 and 61. The new
ingredient is a three-label block of length 16671 in place of 6949.
It enters twice for six colours.

The length-ten block modulo 111 of
[go6602, ProofXiv](https://proofxiv.org/papers/e035f0fd-de25-4a2d-a01c-c3d60902778b)
uses an additive twist of a cubic character. Here we use the opposite sign
and a different prime. Write χ(2^j mod 5557) = j mod 3 and χ(0) = 0.
Label x by χ(x mod 5557) − x modulo three.

The key finite test asks whether every cyclic window of length seventeen
modulo 5557 meets each of the nine patterns c + i t modulo three at some
offset i away from residue zero. Dilation then handles every step d nonzero
modulo 5557 by taking t = d mod 3. If 5557 divides d but 16671 does not,
the twist alone cycles through the three labels. See `cubicLabel_hits` for the
two cases, `Windows.progression` for dilation and `check_sound` for the
packed certificate. All inputs are checked in Lean.

`lt_W_iff` translates the zero-based witnesses to strict bounds on the
least length with the standard positive-index forcing property.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

/-- The factor 16671 applies at any palette size, using groups of size ⌈r/3⌉. -/
theorem cubic_inflation {r n : Nat} (hr : 0 < r)
    (base : Avoids (2*r/3) n) : Avoids r (16671*n) :=
  cubic_block.inflate base ((r+2)/3) (by decide) (by omega) (by omega) (by omega)

/-- The resulting recurrence for the least forcing length. -/
theorem cubic_recurrence (r : Nat) (hr : 2 ≤ r) :
    16671 * (W (2*r/3) - 1) < W r := by
  let s := 2*r/3
  have hs : 0 < s := by unfold s; omega
  have pos : 0 < W s :=
    lt_W_iff.mpr ⟨fun _ => ⟨0, hs⟩, fun _ _ _ he => by omega⟩
  exact lt_W_iff.mpr (cubic_inflation (by omega)
    (lt_W_iff.mp (show W s - 1 < W s by omega)))

theorem three_colours : 773497340367 < W 3 :=
  lt_W_iff.mpr (cubic_inflation (r := 3) (by decide) binary_interval)

theorem four_colours : 1006320039817467 < W 4 :=
  lt_W_iff.mpr (quartic_block.inflate (lt_W_iff.mp three_colours) 1
    (by decide) (by decide) (by decide) (by decide))

theorem five_colours : 61385522428865487 < W 5 :=
  lt_W_iff.mpr (quintic_block.inflate (lt_W_iff.mp four_colours) 1
    (by decide) (by decide) (by decide) (by decide))

theorem six_colours : 16776361383796992357 < W 6 :=
  lt_W_iff.mpr (cubic_inflation (r := 6) (by decide) (lt_W_iff.mp four_colours))

end TruthMines.VanDerWaerdenSeventeen
