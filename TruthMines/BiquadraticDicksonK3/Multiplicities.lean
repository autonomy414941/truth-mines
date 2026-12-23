module

public import TruthMines.BiquadraticDicksonK3.CharacterSum

/-!
# Multiplicities of the forty character values

The two tables of finite-field labels have no repetitions. Every
nonzero residue finds a label. Both assertions and all four multiplicity
vectors are checked by kernel reduction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

def valid (p g t : ℕ) : Prop :=
  (labels p g).Nodup ∧ (indices p g t).length = p - 3 ∧
    (indices p g t).all (fun x => x < 40) = true

theorem valid41_2 : valid 41 6 2 := by
  unfold valid
  decide +kernel

theorem tally41_2 : tally (indices 41 6 2) =
    [2,2,1,3,1,2,0,1,1,1,2,0,2,2,1,1,1,2,1,0,0,1,2,3,1,0,1,1,0,0,0,0,1,0,1,1,0,0,0,0] := by
  decide +kernel

theorem valid41_8 : valid 41 6 8 := by
  unfold valid
  decide +kernel

theorem tally41_8 : tally (indices 41 6 8) =
    [1,1,2,0,2,1,1,1,0,2,2,2,2,0,0,2,1,1,0,1,2,1,1,0,0,1,0,0,0,2,1,4,1,0,2,0,0,1,0,0] := by
  decide +kernel

theorem valid281_2 : valid 281 3 2 := by
  unfold valid
  decide +kernel

theorem tally281_2 : tally (indices 281 3 2) =
    [6,7,13,4,9,9,6,7,8,11,4,7,3,9,4,9,8,7,10,11,6,12,10,9,9,2,2,7,8,2,2,12,3,4,14,2,8,7,5,2] := by
  decide +kernel

theorem valid281_8 : valid 281 3 8 := by
  unfold valid
  decide +kernel

theorem tally281_8 : tally (indices 281 3 8) =
    [8,6,2,8,8,5,12,16,4,4,4,6,7,4,9,5,7,6,2,4,8,6,4,4,8,5,14,6,4,10,4,6,7,8,9,5,7,16,10,10] := by
  decide +kernel

end Sample


end TruthMines.BiquadraticDicksonK3
