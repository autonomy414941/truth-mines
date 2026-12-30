module

public import TruthMines.Core.Verification.KernelFixedPoint

/-! # Integer Bessel evaluators shared by the radial certificate checkers -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.BesselFixedPoint

open TruthMines.Core.Verification.KernelFixedPoint

/-- High-precision internal scale `2^60` for positive even/odd Bessel series evaluation on `[0, 16)`. -/
def B_SER : Nat := 1152921504606846976

/-- Scale ratio `B_SER / B_LO = 2^29`. -/
def SER_TO_LO : Nat := 536870912

/-- Exact `2^48`-scaled Hankel amplitude numerator (`hankelAmp = HANKEL_AMP_HI / B_HI`). -/
def HANKEL_AMP_HI : Nat := 158805249889499

def j0EvenDens : List Nat := [4, 144, 900, 3136, 8100, 17424, 33124, 57600, 93636, 144400, 213444, 304704, 422500, 571536]
def j0OddDens  : List Nat := [36, 400, 1764, 5184, 12100, 24336, 44100, 73984, 116964, 176400, 256036, 360000, 492804, 659344]
def om4EvenDens : List Nat := [12, 240, 1260, 4032, 9900, 20592, 38220, 65280, 104652, 159600, 233772, 331200, 456300, 613872]
def om4OddDens  : List Nat := [72, 600, 2352, 6480, 14520, 28392, 50400, 83232, 129960, 194040, 279312, 390000, 530712, 706440]
def om6EvenDens : List Nat := [24, 360, 1680, 5040, 11880, 24024, 43680, 73440, 116280, 175560, 255024, 358800, 491400, 657720]
def om6OddDens  : List Nat := [120, 840, 3024, 7920, 17160, 32760, 57120, 93024, 143640, 212520, 303600, 421200, 570024, 755160]

def om8EvenDens : List Nat := [40, 504, 2160, 6160, 14040, 27720, 49504, 82080, 128520, 192280, 277200, 387504, 527800, 703080]
def om8OddDens  : List Nat := [180, 1120, 3780, 9504, 20020, 37440, 64260, 103360, 158004, 231840, 328900, 453600, 610740, 805504]

/-- Positive nested-ratio Horner evaluator at scale `B_SER = 2^60` (zero `Nat.sub`). -/
def evalPosHorner (w : Nat) : List Nat → Nat
  | [] => B_SER
  | d :: ds =>
    let acc := evalPosHorner w ds
    Nat.add B_SER (Nat.div (Nat.mul w acc) (Nat.mul d B_SER))

/-- Evaluates `⌊2^31 * (even - z/(ν+1) * odd)⌋` from `u = ⌊2^60 * z⌋` and `w = ⌊u² / 2^60⌋`. -/
def evalSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  let ev := evalPosHorner w evenDens
  let od := Nat.div (Nat.mul u (evalPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_LO)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_LO⟩

end TruthMines.Core.Verification.BesselFixedPoint

end
