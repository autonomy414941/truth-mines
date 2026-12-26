module

public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring

/-!
# Termination of the spherical recurrences

For the three exceptional signatures we only need degrees at most 30.
Each row records the coefficients of a homogeneous polynomial in two
variables, in order of increasing exponent of the first variable.
-/

@[expose] public section

namespace SphericalPoints

namespace Table

def atIdx (c : List ℤ) (i : ℕ) : ℤ := c[i]?.getD 0

def next (n j k : ℤ) (d : ℕ) (u v : List ℤ) : List ℤ :=
  List.ofFn fun h : Fin (d+2) =>
    (((n+j-2)*h.val-k*(d-(h.val : ℤ))) * atIdx v h.val) +
    match h.val with
    | 0 => 0
    | i+1 => ((n+k-2)*(d-(i : ℤ))-j*i) * atIdx v i -
        (n-1)*d*(n-d+1)*atIdx u i

def rows (n j k : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([],[1])
  | d+1 =>
    let p := rows n j k d
    (p.2, next n j k d p.1 p.2)

def Stops (n j k : ℕ) : Prop :=
  (rows n j k (n+1)).2 = List.replicate (n+2) 0

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem stop_6_4_4 : Stops 6 4 4 := by unfold Stops; decide +kernel
theorem stop_4_4_6 : Stops 4 4 6 := by unfold Stops; decide +kernel
theorem stop_4_6_4 : Stops 4 6 4 := by unfold Stops; decide +kernel
theorem stop_12_8_6 : Stops 12 8 6 := by unfold Stops; decide +kernel
theorem stop_12_6_8 : Stops 12 6 8 := by unfold Stops; decide +kernel
theorem stop_8_6_12 : Stops 8 6 12 := by unfold Stops; decide +kernel
theorem stop_8_12_6 : Stops 8 12 6 := by unfold Stops; decide +kernel
theorem stop_6_12_8 : Stops 6 12 8 := by unfold Stops; decide +kernel
theorem stop_6_8_12 : Stops 6 8 12 := by unfold Stops; decide +kernel
theorem stop_30_20_12 : Stops 30 20 12 := by unfold Stops; decide +kernel
theorem stop_30_12_20 : Stops 30 12 20 := by unfold Stops; decide +kernel
theorem stop_20_12_30 : Stops 20 12 30 := by unfold Stops; decide +kernel
theorem stop_20_30_12 : Stops 20 30 12 := by unfold Stops; decide +kernel
theorem stop_12_30_20 : Stops 12 30 20 := by unfold Stops; decide +kernel
theorem stop_12_20_30 : Stops 12 20 30 := by unfold Stops; decide +kernel

theorem stop_two (k : ℕ) : Stops 2 k k := by
  unfold Stops
  change [_,_,_,_] = [0,0,0,0]
  simp [rows, next, atIdx, List.ofFn_succ]

end Table

end SphericalPoints
