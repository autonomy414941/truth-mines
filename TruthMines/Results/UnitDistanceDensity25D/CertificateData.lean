module

public import TruthMines.Results.UnitDistanceDensity25D.IntervalChecker

/-!
# Certified Twelve-Rung Spherical and Planar Hypermetric Dual Parameters for `ℝ²⁵`

Defines the rational dual certificate `cert25D` over common denominator `W_DEN = 10¹³`
(`B = 495000 / 10¹³ = 99 / 2000000000 = 4.95 × 10⁻⁸ < 1 / 20202020`), combining the 12-rung
odd-dimensional spherical Bessel ladder `(Ω₂₅, Ω₂₃, …, Ω₃)` with `2` dyadic collinear rational
hypermetric cuts across `5` reduced rational radii, and proves
`cert25D_global_ok : checkGlobalCert25D cert25D = true` purely in the Lean 4 kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def cert25D : GlobalCert25D where
  bBoundNum := 495000
  c25 := sOfNat 13620517437434
  c23 := sNegNat 53265310416745
  c21 := sOfNat 111915089060963
  c19 := sNegNat 132027509211964
  c17 := sOfNat 107523573296108
  c15 := sNegNat 54568951384947
  c13 := sOfNat 20448024372315
  c11 := sNegNat 4336634246321
  c9 := sOfNat 732957851646
  c7 := sNegNat 44770031522
  c5 := sOfNat 3012778033
  c3 := sZero
  zZeroScaled := 105202
  mQuadUb := 27157258621914
  smallRQuad2 := 603
  unitA2Mag := 27241034874868
  errG := 2021342264369812
  errL := 67797688117484432
  tTail := 550
  cuts := [
    { arity := 3
      coordDen := 32
      pts := [(sZero, sZero), (sOfNat 1, sZero), (sOfNat 3, sZero)]
      bs := [sOfNat 1, sNegNat 1, sOfNat 1]
      weightNum := 292192
      distIdxMat := [[0, 1, 3], [1, 0, 2], [3, 2, 0]] },
    { arity := 3
      coordDen := 16
      pts := [(sZero, sZero), (sOfNat 1, sZero), (sOfNat 2, sZero)]
      bs := [sOfNat 1, sNegNat 1, sOfNat 1]
      weightNum := 150207
      distIdxMat := [[0, 2, 4], [2, 0, 2], [4, 2, 0]] }
  ]
  rads := [
    { rNum := 1, rDen := 32, rHi := 8796093022208, alpha := sOfNat 584384 },
    { rNum := 1, rDen := 16, rHi := 17592186044416, alpha := sOfNat 1185212 },
    { rNum := 3, rDen := 32, rHi := 26388279066624, alpha := sNegNat 584384 },
    { rNum := 1, rDen := 8, rHi := 35184372088832, alpha := sNegNat 300414 },
    { rNum := 1, rDen := 1, rHi := 281474976710656, alpha := sOfNat 27241034874868 }
  ]

theorem cert25D_global_ok : checkGlobalCert25D cert25D = true := by
  decide +kernel

/-! ### Call-by-Value Forced Bit-Shift Kernel Evaluator Equivalent to `checkBandChain25D` -/
def forceNat {α : Type} (x : Nat) (fk : Nat → α) : α :=
  match x with
  | 0 => fk 0
  | n + 1 => fk (Nat.add n 1)

@[simp] theorem forceNat_eq {α : Type} (x : Nat) (fk : Nat → α) : forceNat x fk = fk x := by
  cases x <;> rfl

def forceSInt {α : Type} (s : SInt) (fk : SInt → α) : α :=
  match s.neg with
  | false => forceNat s.mag fun m => fk ⟨false, m⟩
  | true => forceNat s.mag fun m => fk ⟨true, m⟩

@[simp] theorem forceSInt_eq {α : Type} (s : SInt) (fk : SInt → α) : forceSInt s fk = fk s := by
  rcases s with ⟨_ | _, _ | m⟩ <;> rfl

private theorem shiftRight_136_div_eq (X d : Nat) :
    Nat.div (Nat.shiftRight X 136) d = Nat.div X (Nat.mul d B_SER) := by
  change (X >>> 136) / d = X / (d * B_SER)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hb : (2 ^ 136 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_136_eq (X : Nat) :
    Nat.shiftRight X 136 = Nat.div X B_SER := by
  change X >>> 136 = X / B_SER
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 136 : Nat) = B_SER := by decide +kernel
  rw [hb]

private theorem shiftLeft_136_eq (X : Nat) :
    Nat.shiftLeft X 136 = Nat.mul B_SER X := by
  change X <<< 136 = B_SER * X
  rw [Nat.shiftLeft_eq]
  have hb : (2 ^ 136 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_96_eq (X : Nat) :
    Nat.shiftRight X 96 = Nat.div X SER_TO_EVAL := by
  change X >>> 96 = X / SER_TO_EVAL
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 96 : Nat) = SER_TO_EVAL := by decide +kernel
  rw [hb]

def fastPosHornerShift (w : Nat) : List Nat → Nat
  | [] => 87112285931760246646623899502532662132736
  | d :: ds =>
    Nat.add 87112285931760246646623899502532662132736
      (Nat.div (Nat.shiftRight (Nat.mul w (fastPosHornerShift w ds)) 136) d)

private theorem fastPosHornerShift_eq (w : Nat) :
    ∀ ds : List Nat, fastPosHornerShift w ds = evalPosHorner w ds
  | [] => rfl
  | d :: ds => by
    simp only [fastPosHornerShift, evalPosHorner, fastPosHornerShift_eq w ds, shiftRight_136_div_eq]
    rfl

def fastHorner_om3Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 84263220))) 136) 74744670))) 136) 66056256))) 136) 58148250))) 136) 50972460))) 136) 44482230))) 136) 38632440))) 136) 33379506))) 136) 28681380))) 136) 24497550))) 136) 20789040))) 136) 17518410))) 136) 14649756))) 136) 12148710))) 136) 9982440))) 136) 8119650))) 136) 6530580))) 136) 5187006))) 136) 4062240))) 136) 3131130))) 136) 2370060))) 136) 1756950))) 136) 1271256))) 136) 893970))) 136) 607620))) 136) 396270))) 136) 245520))) 136) 142506))) 136) 75900))) 136) 35910))) 136) 14280))) 136) 4290))) 136) 756))) 136) 30))
private theorem fastHorner_om3Even_eq (w : Nat) :
    fastHorner_om3Even w = evalPosHorner w (evenDensOf 3) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om3Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 89349756))) 136) 79397010))) 136) 70299840))) 136) 62007750))) 136) 54471780))) 136) 47644506))) 136) 41480040))) 136) 35934030))) 136) 30963660))) 136) 26527650))) 136) 22586256))) 136) 19101270))) 136) 16036020))) 136) 13355370))) 136) 11025720))) 136) 9015006))) 136) 7292700))) 136) 5829810))) 136) 4598880))) 136) 3573990))) 136) 2730756))) 136) 2046330))) 136) 1499400))) 136) 1070190))) 136) 740460))) 136) 493506))) 136) 314160))) 136) 188790))) 136) 105300))) 136) 53130))) 136) 23256))) 136) 8190))) 136) 1980))) 136) 210))
private theorem fastHorner_om3Odd_eq (w : Nat) :
    fastHorner_om3Odd w = evalPosHorner w (oddDensOf 3) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om5Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 86759908))) 136) 77026950))) 136) 68136768))) 136) 60039250))) 136) 52685820))) 136) 46029438))) 136) 40024600))) 136) 34627338))) 136) 29795220))) 136) 25487350))) 136) 21664368))) 136) 18288450))) 136) 15323308))) 136) 12734190))) 136) 10487880))) 136) 8552698))) 136) 6898500))) 136) 5496678))) 136) 4320160))) 136) 3343410))) 136) 2542428))) 136) 1894750))) 136) 1379448))) 136) 977130))) 136) 669940))) 136) 441558))) 136) 277200))) 136) 163618))) 136) 89100))) 136) 43470))) 136) 18088))) 136) 5850))) 136) 1188))) 136) 70))
private theorem fastHorner_om5Even_eq (w : Nat) :
    fastHorner_om5Even w = evalPosHorner w (evenDensOf 5) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om5Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 91958508))) 136) 81784890))) 136) 72479680))) 136) 63991998))) 136) 56272500))) 136) 49273378))) 136) 42948360))) 136) 37252710))) 136) 32143228))) 136) 27578250))) 136) 23517648))) 136) 19922830))) 136) 16756740))) 136) 13983858))) 136) 11570200))) 136) 9483318))) 136) 7692300))) 136) 6167770))) 136) 4881888))) 136) 3808350))) 136) 2922388))) 136) 2200770))) 136) 1621800))) 136) 1165318))) 136) 812700))) 136) 546858))) 136) 352240))) 136) 214830))) 136) 122148))) 136) 63250))) 136) 28728))) 136) 10710))) 136) 2860))) 136) 378))
private theorem fastHorner_om5Odd_eq (w : Nat) :
    fastHorner_om5Odd w = evalPosHorner w (oddDensOf 5) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om7Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 89293044))) 136) 79343550))) 136) 70249536))) 136) 61960506))) 136) 54427500))) 136) 47603094))) 136) 41441400))) 136) 35898066))) 136) 30930276))) 136) 26496750))) 136) 22557744))) 136) 19075050))) 136) 16011996))) 136) 13333446))) 136) 11005800))) 136) 8996994))) 136) 7276500))) 136) 5815326))) 136) 4586016))) 136) 3562650))) 136) 2720844))) 136) 2037750))) 136) 1492056))) 136) 1063986))) 136) 735300))) 136) 489294))) 136) 310800))) 136) 186186))) 136) 103356))) 136) 51750))) 136) 22344))) 136) 7650))) 136) 1716))) 136) 126))
private theorem fastHorner_om7Even_eq (w : Nat) :
    fastHorner_om7Even w = evalPosHorner w (evenDensOf 7) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om7Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 94604796))) 136) 84208146))) 136) 74692800))) 136) 66007494))) 136) 58102500))) 136) 50929626))) 136) 44442216))) 136) 38595150))) 136) 33344844))) 136) 28649250))) 136) 24467856))) 136) 20761686))) 136) 17493300))) 136) 14626794))) 136) 12127800))) 136) 9963486))) 136) 8102556))) 136) 6515250))) 136) 5173344))) 136) 4050150))) 136) 3120516))) 136) 2360826))) 136) 1749000))) 136) 1264494))) 136) 888300))) 136) 602946))) 136) 392496))) 136) 242550))) 136) 140244))) 136) 74250))) 136) 34776))) 136) 13566))) 136) 3900))) 136) 594))
private theorem fastHorner_om7Odd_eq (w : Nat) :
    fastHorner_om7Odd w = evalPosHorner w (oddDensOf 7) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om9Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 91862628))) 136) 81694470))) 136) 72394560))) 136) 63912018))) 136) 56197500))) 136) 49203198))) 136) 42882840))) 136) 37191690))) 136) 32086548))) 136) 27525750))) 136) 23469168))) 136) 19878210))) 136) 16715820))) 136) 13946478))) 136) 11536200))) 136) 9452538))) 136) 7664580))) 136) 6142950))) 136) 4859808))) 136) 3788850))) 136) 2905308))) 136) 2185950))) 136) 1609080))) 136) 1154538))) 136) 803700))) 136) 539478))) 136) 346320))) 136) 210210))) 136) 118668))) 136) 60750))) 136) 27048))) 136) 9690))) 136) 2340))) 136) 198))
private theorem fastHorner_om9Even_eq (w : Nat) :
    fastHorner_om9Even w = evalPosHorner w (evenDensOf 9) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om9Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 97288620))) 136) 86666778))) 136) 76939200))) 136) 68054238))) 136) 59961780))) 136) 52613250))) 136) 45961608))) 136) 39961350))) 136) 34568508))) 136) 29740650))) 136) 25436880))) 136) 21617838))) 136) 18245700))) 136) 15284178))) 136) 12698520))) 136) 10455510))) 136) 8523468))) 136) 6872250))) 136) 5473248))) 136) 4299390))) 136) 3325140))) 136) 2526498))) 136) 1881000))) 136) 1367718))) 136) 967260))) 136) 661770))) 136) 434928))) 136) 271950))) 136) 159588))) 136) 86130))) 136) 41400))) 136) 16758))) 136) 5100))) 136) 858))
private theorem fastHorner_om9Odd_eq (w : Nat) :
    fastHorner_om9Odd w = evalPosHorner w (oddDensOf 9) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om11Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 94468660))) 136) 84079710))) 136) 74571840))) 136) 65893786))) 136) 57995820))) 136) 50829750))) 136) 44348920))) 136) 38508210))) 136) 33264036))) 136) 28574350))) 136) 24398640))) 136) 20697930))) 136) 17434780))) 136) 14573286))) 136) 12079080))) 136) 9919330))) 136) 8062740))) 136) 6479550))) 136) 5141536))) 136) 4022010))) 136) 3095820))) 136) 2339350))) 136) 1730520))) 136) 1248786))) 136) 875140))) 136) 592110))) 136) 383760))) 136) 235690))) 136) 135036))) 136) 70470))) 136) 32200))) 136) 11970))) 136) 3060))) 136) 286))
private theorem fastHorner_om11Even_eq (w : Nat) :
    fastHorner_om11Even w = evalPosHorner w (evenDensOf 11) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om11Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 100009980))) 136) 89160786))) 136) 79218880))) 136) 70132230))) 136) 61850340))) 136) 54324250))) 136) 47506536))) 136) 41351310))) 136) 35814220))) 136) 30852450))) 136) 26424720))) 136) 22491286))) 136) 19013940))) 136) 15956010))) 136) 13282360))) 136) 10959390))) 136) 8955036))) 136) 7238770))) 136) 5781600))) 136) 4556070))) 136) 3536260))) 136) 2697786))) 136) 2017800))) 136) 1474990))) 136) 1049580))) 136) 723330))) 136) 479536))) 136) 303030))) 136) 180180))) 136) 98890))) 136) 48600))) 136) 20286))) 136) 6460))) 136) 1170))
private theorem fastHorner_om11Odd_eq (w : Nat) :
    fastHorner_om11Odd w = evalPosHorner w (oddDensOf 11) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om13Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 97111140))) 136) 86499270))) 136) 76781376))) 136) 67905810))) 136) 59822460))) 136) 52482750))) 136) 45839640))) 136) 39847626))) 136) 34462740))) 136) 29642550))) 136) 25346160))) 136) 21534210))) 136) 18168876))) 136) 15213870))) 136) 12634440))) 136) 10397370))) 136) 8470980))) 136) 6825126))) 136) 5431200))) 136) 4262130))) 136) 3292380))) 136) 2497950))) 136) 1856376))) 136) 1346730))) 136) 949620))) 136) 647190))) 136) 423120))) 136) 262626))) 136) 152460))) 136) 80910))) 136) 37800))) 136) 14490))) 136) 3876))) 136) 390))
private theorem fastHorner_om13Even_eq (w : Nat) :
    fastHorner_om13Even w = evalPosHorner w (evenDensOf 13) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om13Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 102768876))) 136) 91690170))) 136) 81531840))) 136) 72241470))) 136) 63768180))) 136) 56062626))) 136) 49077000))) 136) 42765030))) 136) 37081980))) 136) 31984650))) 136) 27431376))) 136) 23382030))) 136) 19798020))) 136) 16642290))) 136) 13879320))) 136) 11475126))) 136) 9397260))) 136) 7614810))) 136) 6098400))) 136) 4820190))) 136) 3753876))) 136) 2874690))) 136) 2159400))) 136) 1586310))) 136) 1135260))) 136) 787626))) 136) 526320))) 136) 335790))) 136) 202020))) 136) 112530))) 136) 56376))) 136) 24150))) 136) 7980))) 136) 1530))
private theorem fastHorner_om13Odd_eq (w : Nat) :
    fastHorner_om13Odd w = evalPosHorner w (oddDensOf 13) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om15Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 99790068))) 136) 88953150))) 136) 79023168))) 136) 69948090))) 136) 61677420))) 136) 54162198))) 136) 47355000))) 136) 41209938))) 136) 35682660))) 136) 30730350))) 136) 26311728))) 136) 22387050))) 136) 18918108))) 136) 15868230))) 136) 13202280))) 136) 10886658))) 136) 8889300))) 136) 7179678))) 136) 5728800))) 136) 4509210))) 136) 3494988))) 136) 2661750))) 136) 1986648))) 136) 1448370))) 136) 1027140))) 136) 704718))) 136) 464400))) 136) 291018))) 136) 170940))) 136) 92070))) 136) 43848))) 136) 17250))) 136) 4788))) 136) 510))
private theorem fastHorner_om15Even_eq (w : Nat) :
    fastHorner_om15Even w = evalPosHorner w (evenDensOf 15) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om15Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 105565308))) 136) 94254930))) 136) 83878080))) 136) 74381958))) 136) 65715300))) 136) 57828378))) 136) 50673000))) 136) 44202510))) 136) 38371788))) 136) 33137250))) 136) 28456848))) 136) 24290070))) 136) 20597940))) 136) 17343018))) 136) 14489400))) 136) 12002718))) 136) 9850140))) 136) 8000370))) 136) 6423648))) 136) 5091750))) 136) 3977988))) 136) 3057210))) 136) 2305800))) 136) 1701678))) 136) 1224300))) 136) 854658))) 136) 575280))) 136) 370230))) 136) 225108))) 136) 127050))) 136) 64728))) 136) 28350))) 136) 9660))) 136) 1938))
private theorem fastHorner_om15Odd_eq (w : Nat) :
    fastHorner_om15Odd w = evalPosHorner w (oddDensOf 15) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om17Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 102505444))) 136) 91441350))) 136) 81297216))) 136) 72020626))) 136) 63560700))) 136) 55868094))) 136) 48895000))) 136) 42595146))) 136) 36923796))) 136) 31837750))) 136) 27295344))) 136) 23256450))) 136) 19682476))) 136) 16536366))) 136) 13782600))) 136) 11387194))) 136) 9317700))) 136) 7543206))) 136) 6034336))) 136) 4763250))) 136) 3703644))) 136) 2830750))) 136) 2121336))) 136) 1553706))) 136) 1107700))) 136) 764694))) 136) 507600))) 136) 320866))) 136) 190476))) 136) 103950))) 136) 50344))) 136) 20250))) 136) 5796))) 136) 646))
private theorem fastHorner_om17Even_eq (w : Nat) :
    fastHorner_om17Even w = evalPosHorner w (evenDensOf 17) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om17Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 108399276))) 136) 96855066))) 136) 86257600))) 136) 76553694))) 136) 67691700))) 136) 59621506))) 136) 52294536))) 136) 45663750))) 136) 39683644))) 136) 34310250))) 136) 29501136))) 136) 25215406))) 136) 21413700))) 136) 18058194))) 136) 15112600))) 136) 12542166))) 136) 10313676))) 136) 8395450))) 136) 6757344))) 136) 5370750))) 136) 4208596))) 136) 3245346))) 136) 2457000))) 136) 1821094))) 136) 1316700))) 136) 924426))) 136) 626416))) 136) 406350))) 136) 249444))) 136) 142450))) 136) 73656))) 136) 32886))) 136) 11500))) 136) 2394))
private theorem fastHorner_om17Odd_eq (w : Nat) :
    fastHorner_om17Odd w = evalPosHorner w (oddDensOf 17) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om19Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 105257268))) 136) 93963870))) 136) 83603520))) 136) 74123418))) 136) 65472300))) 136) 57600438))) 136) 50459640))) 136) 44003250))) 136) 38186148))) 136) 32964750))) 136) 28297008))) 136) 24142410))) 136) 20461980))) 136) 17218278))) 136) 14375400))) 136) 11898978))) 136) 9756180))) 136) 7915710))) 136) 6347808))) 136) 5024250))) 136) 3918348))) 136) 3004950))) 136) 2260440))) 136) 1662738))) 136) 1191300))) 136) 827118))) 136) 552720))) 136) 352170))) 136) 211068))) 136) 116550))) 136) 57288))) 136) 23490))) 136) 6900))) 136) 798))
private theorem fastHorner_om19Even_eq (w : Nat) :
    fastHorner_om19Even w = evalPosHorner w (evenDensOf 19) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om19Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 111270780))) 136) 99490578))) 136) 88670400))) 136) 78756678))) 136) 69697380))) 136) 61442010))) 136) 53941608))) 136) 47148750))) 136) 41017548))) 136) 35503650))) 136) 30564240))) 136) 26158038))) 136) 22245300))) 136) 18787818))) 136) 15748920))) 136) 13093470))) 136) 10787868))) 136) 8800050))) 136) 7099488))) 136) 5657190))) 136) 4445700))) 136) 3439098))) 136) 2613000))) 136) 1944558))) 136) 1412460))) 136) 996930))) 136) 679728))) 136) 444150))) 136) 275028))) 136) 158730))) 136) 83160))) 136) 37758))) 136) 13500))) 136) 2898))
private theorem fastHorner_om19Odd_eq (w : Nat) :
    fastHorner_om19Odd w = evalPosHorner w (oddDensOf 19) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om21Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 108045540))) 136) 96520710))) 136) 85942080))) 136) 76256466))) 136) 67412220))) 136) 59359230))) 136) 52048920))) 136) 45434250))) 136) 39469716))) 136) 34111350))) 136) 29316720))) 136) 25044930))) 136) 21256620))) 136) 17913966))) 136) 14980680))) 136) 12422010))) 136) 10204740))) 136) 8297190))) 136) 6669216))) 136) 5292210))) 136) 4139100))) 136) 3184350))) 136) 2403960))) 136) 1775466))) 136) 1277940))) 136) 891990))) 136) 599760))) 136) 384930))) 136) 232716))) 136) 129870))) 136) 64680))) 136) 26970))) 136) 8100))) 136) 966))
private theorem fastHorner_om21Even_eq (w : Nat) :
    fastHorner_om21Even w = evalPosHorner w (evenDensOf 21) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om21Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 114179820))) 136) 102161466))) 136) 91116480))) 136) 80990910))) 136) 71732340))) 136) 63289890))) 136) 55614216))) 136) 48657510))) 136) 42373500))) 136) 36717450))) 136) 31646160))) 136) 27117966))) 136) 23092740))) 136) 19531890))) 136) 16398360))) 136) 13656630))) 136) 11272716))) 136) 9214170))) 136) 7450080))) 136) 5951070))) 136) 4689300))) 136) 3638466))) 136) 2773800))) 136) 2072070))) 136) 1511580))) 136) 1072170))) 136) 735216))) 136) 483630))) 136) 301860))) 136) 175890))) 136) 93240))) 136) 42966))) 136) 15660))) 136) 3450))
private theorem fastHorner_om21Odd_eq (w : Nat) :
    fastHorner_om21Odd w = evalPosHorner w (oddDensOf 21) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om23Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 110870260))) 136) 99111870))) 136) 88312896))) 136) 78419770))) 136) 69380460))) 136) 61144470))) 136) 53662840))) 136) 46888146))) 136) 40774500))) 136) 35277550))) 136) 30354480))) 136) 25964010))) 136) 22066396))) 136) 18623430))) 136) 15598440))) 136) 12956290))) 136) 10663380))) 136) 8687646))) 136) 6998560))) 136) 5567130))) 136) 4365900))) 136) 3368950))) 136) 2551896))) 136) 1891890))) 136) 1367620))) 136) 959310))) 136) 648720))) 136) 419146))) 136) 255420))) 136) 143910))) 136) 72520))) 136) 30690))) 136) 9396))) 136) 1150))
private theorem fastHorner_om23Even_eq (w : Nat) :
    fastHorner_om23Even w = evalPosHorner w (evenDensOf 23) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om23Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 117126396))) 136) 104867730))) 136) 93595840))) 136) 83256390))) 136) 73796580))) 136) 65165146))) 136) 57312360))) 136) 50190030))) 136) 43751500))) 136) 37951650))) 136) 32746896))) 136) 28095190))) 136) 23956020))) 136) 20290410))) 136) 17060920))) 136) 14231646))) 136) 11768220))) 136) 9637810))) 136) 7809120))) 136) 6252390))) 136) 4939396))) 136) 3843450))) 136) 2939400))) 136) 2203630))) 136) 1614060))) 136) 1150146))) 136) 792880))) 136) 524790))) 136) 329940))) 136) 193930))) 136) 103896))) 136) 48510))) 136) 17980))) 136) 4050))
private theorem fastHorner_om23Odd_eq (w : Nat) :
    fastHorner_om23Odd w = evalPosHorner w (oddDensOf 23) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om25Even (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 113731428))) 136) 101737350))) 136) 90715968))) 136) 80613330))) 136) 71377020))) 136) 62956158))) 136) 55301400))) 136) 48364938))) 136) 42100500))) 136) 36463350))) 136) 31410288))) 136) 26899650))) 136) 22891308))) 136) 19346670))) 136) 16228680))) 136) 13501818))) 136) 11132100))) 136) 9087078))) 136) 7335840))) 136) 5849010))) 136) 4598748))) 136) 3558750))) 136) 2704248))) 136) 2012010))) 136) 1460340))) 136) 1029078))) 136) 699600))) 136) 454818))) 136) 279180))) 136) 158670))) 136) 80808))) 136) 34650))) 136) 10788))) 136) 1350))
private theorem fastHorner_om25Even_eq (w : Nat) :
    fastHorner_om25Even w = evalPosHorner w (evenDensOf 25) := by
  rw [← fastPosHornerShift_eq]; rfl

def fastHorner_om25Odd (w : Nat) : Nat :=
  (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w (Nat.add 87112285931760246646623899502532662132736 (Nat.div (Nat.shiftRight (Nat.mul w 87112285931760246646623899502532662132736) 136) 120110508))) 136) 107609370))) 136) 96108480))) 136) 85553118))) 136) 75890100))) 136) 67067778))) 136) 59036040))) 136) 51746310))) 136) 45151548))) 136) 39206250))) 136) 33866448))) 136) 29089710))) 136) 24835140))) 136) 21063378))) 136) 17736600))) 136) 14818518))) 136) 12274380))) 136) 10070970))) 136) 8176608))) 136) 6561150))) 136) 5195988))) 136) 4054050))) 136) 3109800))) 136) 2339238))) 136) 1719900))) 136) 1230858))) 136) 852720))) 136) 567630))) 136) 359268))) 136) 212850))) 136) 115128))) 136) 54390))) 136) 20460))) 136) 4698))
private theorem fastHorner_om25Odd_eq (w : Nat) :
    fastHorner_om25Odd w = evalPosHorner w (oddDensOf 25) := by
  rw [← fastPosHornerShift_eq]; rfl

@[inline] def finishSeries25D (d ev od0 u : Nat) : SInt :=
  forceNat ev fun ev =>
  forceNat (Nat.div (Nat.shiftRight (Nat.mul u od0) 136) d) fun od =>
  if Nat.ble od ev then ⟨false, Nat.shiftRight (Nat.sub ev od) 96⟩
  else ⟨true, Nat.shiftRight (Nat.sub od ev) 96⟩

private theorem finishSeries25D_eq_dens (d : Nat) (ev od0 : Nat) (edens odens : List Nat) (u w : Nat)
    (hev : ev = evalPosHorner w edens)
    (hod : od0 = evalPosHorner w odens) :
    finishSeries25D d ev od0 u = evalSeriesUW d edens odens u w := by
  subst hev; subst hod
  unfold finishSeries25D evalSeriesUW sOfNat
  simp only [forceNat_eq, shiftRight_136_div_eq, shiftRight_96_eq]

private theorem finishSeries25D_eq (d : Nat) (ev od0 u w : Nat)
    (hev : ev = evalPosHorner w (evenDensOf d))
    (hod : od0 = evalPosHorner w (oddDensOf d)) :
    finishSeries25D d ev od0 u = evalSeriesEval25D d u w :=
  finishSeries25D_eq_dens d ev od0 (evenDensOf d) (oddDensOf d) u w hev hod

private theorem fastHorner_om25Even_raw :
    ∀ w : Nat, fastHorner_om25Even w = evalPosHorner w om25EvenDens :=
  fastHorner_om25Even_eq

private theorem fastHorner_om25Odd_raw :
    ∀ w : Nat, fastHorner_om25Odd w = evalPosHorner w om25OddDens :=
  fastHorner_om25Odd_eq

def fastSeriesSingle25D (d u w : Nat) : SInt :=
  if Nat.beq d 3 then finishSeries25D 3 (fastHorner_om3Even w) (fastHorner_om3Odd w) u
  else if Nat.beq d 5 then finishSeries25D 5 (fastHorner_om5Even w) (fastHorner_om5Odd w) u
  else if Nat.beq d 7 then finishSeries25D 7 (fastHorner_om7Even w) (fastHorner_om7Odd w) u
  else if Nat.beq d 9 then finishSeries25D 9 (fastHorner_om9Even w) (fastHorner_om9Odd w) u
  else if Nat.beq d 11 then finishSeries25D 11 (fastHorner_om11Even w) (fastHorner_om11Odd w) u
  else if Nat.beq d 13 then finishSeries25D 13 (fastHorner_om13Even w) (fastHorner_om13Odd w) u
  else if Nat.beq d 15 then finishSeries25D 15 (fastHorner_om15Even w) (fastHorner_om15Odd w) u
  else if Nat.beq d 17 then finishSeries25D 17 (fastHorner_om17Even w) (fastHorner_om17Odd w) u
  else if Nat.beq d 19 then finishSeries25D 19 (fastHorner_om19Even w) (fastHorner_om19Odd w) u
  else if Nat.beq d 21 then finishSeries25D 21 (fastHorner_om21Even w) (fastHorner_om21Odd w) u
  else if Nat.beq d 23 then finishSeries25D 23 (fastHorner_om23Even w) (fastHorner_om23Odd w) u
  else finishSeries25D d (fastHorner_om25Even w) (fastHorner_om25Odd w) u

private theorem if_true_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem if_false_true {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

theorem fastSeriesSingle25D_eq (d u w : Nat) :
    fastSeriesSingle25D d u w = evalSeriesEval25D d u w := by
  unfold fastSeriesSingle25D
  cases h3 : Nat.beq d 3
  · rw [if_false_true]
    cases h5 : Nat.beq d 5
    · rw [if_false_true]
      cases h7 : Nat.beq d 7
      · rw [if_false_true]
        cases h9 : Nat.beq d 9
        · rw [if_false_true]
          cases h11 : Nat.beq d 11
          · rw [if_false_true]
            cases h13 : Nat.beq d 13
            · rw [if_false_true]
              cases h15 : Nat.beq d 15
              · rw [if_false_true]
                cases h17 : Nat.beq d 17
                · rw [if_false_true]
                  cases h19 : Nat.beq d 19
                  · rw [if_false_true]
                    cases h21 : Nat.beq d 21
                    · rw [if_false_true]
                      cases h23 : Nat.beq d 23
                      · rw [if_false_true]
                        unfold evalSeriesEval25D
                        have hev : evenDensOf d = om25EvenDens := by
                          unfold evenDensOf
                          simp only [h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23,
                            Bool.false_eq_true, ↓reduceIte]
                        have hod : oddDensOf d = om25OddDens := by
                          unfold oddDensOf
                          simp only [h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23,
                            Bool.false_eq_true, ↓reduceIte]
                        rw [hev, hod]
                        exact finishSeries25D_eq_dens d _ _ om25EvenDens om25OddDens u w
                          (fastHorner_om25Even_raw w) (fastHorner_om25Odd_raw w)
                      · rw [if_true_true, Nat.beq_eq.mp h23]
                        exact finishSeries25D_eq 23 _ _ u w (fastHorner_om23Even_eq w) (fastHorner_om23Odd_eq w)
                    · rw [if_true_true, Nat.beq_eq.mp h21]
                      exact finishSeries25D_eq 21 _ _ u w (fastHorner_om21Even_eq w) (fastHorner_om21Odd_eq w)
                  · rw [if_true_true, Nat.beq_eq.mp h19]
                    exact finishSeries25D_eq 19 _ _ u w (fastHorner_om19Even_eq w) (fastHorner_om19Odd_eq w)
                · rw [if_true_true, Nat.beq_eq.mp h17]
                  exact finishSeries25D_eq 17 _ _ u w (fastHorner_om17Even_eq w) (fastHorner_om17Odd_eq w)
              · rw [if_true_true, Nat.beq_eq.mp h15]
                exact finishSeries25D_eq 15 _ _ u w (fastHorner_om15Even_eq w) (fastHorner_om15Odd_eq w)
            · rw [if_true_true, Nat.beq_eq.mp h13]
              exact finishSeries25D_eq 13 _ _ u w (fastHorner_om13Even_eq w) (fastHorner_om13Odd_eq w)
          · rw [if_true_true, Nat.beq_eq.mp h11]
            exact finishSeries25D_eq 11 _ _ u w (fastHorner_om11Even_eq w) (fastHorner_om11Odd_eq w)
        · rw [if_true_true, Nat.beq_eq.mp h9]
          exact finishSeries25D_eq 9 _ _ u w (fastHorner_om9Even_eq w) (fastHorner_om9Odd_eq w)
      · rw [if_true_true, Nat.beq_eq.mp h7]
        exact finishSeries25D_eq 7 _ _ u w (fastHorner_om7Even_eq w) (fastHorner_om7Odd_eq w)
    · rw [if_true_true, Nat.beq_eq.mp h5]
      exact finishSeries25D_eq 5 _ _ u w (fastHorner_om5Even_eq w) (fastHorner_om5Odd_eq w)
  · rw [if_true_true, Nat.beq_eq.mp h3]
    exact finishSeries25D_eq 3 _ _ u w (fastHorner_om3Even_eq w) (fastHorner_om3Odd_eq w)

def fastTrigFrom (step : Nat → Nat → SInt → SInt → SInt)
    (dLo dHi invY2 : Nat) (om3 om5 : SInt) : SInt × SInt :=
  if Nat.beq dLo 3 && Nat.beq dHi 5 then (om3, om5)
  else
    forceSInt (step 5 invY2 om3 om5) fun om7 =>
    forceSInt (step 7 invY2 om5 om7) fun om9 =>
    if Nat.beq dLo 7 && Nat.beq dHi 9 then (om7, om9)
    else
      forceSInt (step 9 invY2 om7 om9) fun om11 =>
      forceSInt (step 11 invY2 om9 om11) fun om13 =>
      if Nat.beq dLo 11 && Nat.beq dHi 13 then (om11, om13)
      else
        forceSInt (step 13 invY2 om11 om13) fun om15 =>
        forceSInt (step 15 invY2 om13 om15) fun om17 =>
        if Nat.beq dLo 15 && Nat.beq dHi 17 then (om15, om17)
        else
          forceSInt (step 17 invY2 om15 om17) fun om19 =>
          forceSInt (step 19 invY2 om17 om19) fun om21 =>
          if Nat.beq dLo 19 && Nat.beq dHi 21 then (om19, om21)
          else
            forceSInt (step 21 invY2 om19 om21) fun om23 =>
            forceSInt (step 23 invY2 om21 om23) fun om25 =>
            (om23, om25)

def refTrigFrom (step : Nat → Nat → SInt → SInt → SInt)
    (dLo dHi invY2 : Nat) (om3 om5 : SInt) : SInt × SInt :=
  if Nat.beq dLo 3 && Nat.beq dHi 5 then (om3, om5)
  else
    let om7 := step 5 invY2 om3 om5
    let om9 := step 7 invY2 om5 om7
    if Nat.beq dLo 7 && Nat.beq dHi 9 then (om7, om9)
    else
      let om11 := step 9 invY2 om7 om9
      let om13 := step 11 invY2 om9 om11
      if Nat.beq dLo 11 && Nat.beq dHi 13 then (om11, om13)
      else
        let om15 := step 13 invY2 om11 om13
        let om17 := step 15 invY2 om13 om15
        if Nat.beq dLo 15 && Nat.beq dHi 17 then (om15, om17)
        else
          let om19 := step 17 invY2 om15 om17
          let om21 := step 19 invY2 om17 om19
          if Nat.beq dLo 19 && Nat.beq dHi 21 then (om19, om21)
          else
            let om23 := step 21 invY2 om19 om21
            let om25 := step 23 invY2 om21 om23
            (om23, om25)

private theorem fastTrigFrom_eq (step : Nat → Nat → SInt → SInt → SInt)
    (dLo dHi invY2 : Nat) (om3 om5 : SInt) :
    fastTrigFrom step dLo dHi invY2 om3 om5 = refTrigFrom step dLo dHi invY2 om3 om5 := by
  unfold fastTrigFrom refTrigFrom
  simp only [forceSInt_eq]

def fastTrigInit (mkInvY : Nat) (mkInvY2 : Nat → Nat)
    (mkOm3 : Nat → SInt) (mkOm5 : Nat → SInt → SInt)
    (tail : Nat → SInt → SInt → SInt × SInt) : SInt × SInt :=
  forceNat mkInvY fun invY =>
  forceNat (mkInvY2 invY) fun invY2 =>
  forceSInt (mkOm3 invY) fun om3 =>
  forceSInt (mkOm5 invY2 om3) fun om5 =>
  tail invY2 om3 om5

private theorem fastTrigInit_eq (mkInvY : Nat) (mkInvY2 : Nat → Nat)
    (mkOm3 : Nat → SInt) (mkOm5 : Nat → SInt → SInt)
    (tail1 tail2 : Nat → SInt → SInt → SInt × SInt)
    (ht : ∀ a b c, tail1 a b c = tail2 a b c) :
    fastTrigInit mkInvY mkInvY2 mkOm3 mkOm5 tail1 =
      (let invY := mkInvY
       let invY2 := mkInvY2 invY
       let om3 := mkOm3 invY
       let om5 := mkOm5 invY2 om3
       tail2 invY2 om3 om5) := by
  unfold fastTrigInit
  simp only [forceNat_eq, forceSInt_eq, ht]

def fastTrigPair25D (dLo dHi n dy : Nat) (sVal cVal : SInt) : SInt × SInt :=
  fastTrigInit
    (Nat.div (Nat.mul B_EVAL dy) n)
    (fun invY => Nat.div (Nat.mul invY invY) B_EVAL)
    (fun invY => sTdivNat (sMulNat sVal invY) B_EVAL)
    (fun invY2 om3 => sTdivNat (sMulNat (sAdd om3 (sNeg cVal)) (Nat.mul 3 invY2)) B_EVAL)
    (fun invY2 om3 om5 => fastTrigFrom stepOdd25D dLo dHi invY2 om3 om5)

theorem fastTrigPair25D_eq (dLo dHi n dy : Nat) (sVal cVal : SInt) :
    fastTrigPair25D dLo dHi n dy sVal cVal = evalTrigPair25D dLo dHi n dy sVal cVal :=
  fastTrigInit_eq
    (Nat.div (Nat.mul B_EVAL dy) n)
    (fun invY => Nat.div (Nat.mul invY invY) B_EVAL)
    (fun invY => sTdivNat (sMulNat sVal invY) B_EVAL)
    (fun invY2 om3 => sTdivNat (sMulNat (sAdd om3 (sNeg cVal)) (Nat.mul 3 invY2)) B_EVAL)
    (fun invY2 om3 om5 => fastTrigFrom stepOdd25D dLo dHi invY2 om3 om5)
    (fun invY2 om3 om5 => refTrigFrom stepOdd25D dLo dHi invY2 om3 om5)
    (fun invY2 om3 om5 => fastTrigFrom_eq stepOdd25D dLo dHi invY2 om3 om5)

def fastOmDispatch (nExpr dyExpr : Nat)
    (mkU : Nat → Nat → Nat) (mkW : Nat → Nat)
    (ser1 ser2 : Nat → Nat → SInt)
    (scExpr : SinCosVal)
    (mkS mkC : SinCosVal → SInt)
    (trig : Nat → Nat → SInt → SInt → SInt × SInt) : Bool × SInt × SInt :=
  forceNat nExpr fun n =>
  forceNat dyExpr fun dy =>
  if !(Nat.ble (Nat.mul 40 dy) n) then
    forceNat (mkU n dy) fun u =>
    forceNat (mkW u) fun w =>
    forceSInt (ser1 u w) fun vLo =>
    forceSInt (ser2 u w) fun vHi =>
    (true, vLo, vHi)
  else
    match scExpr with
    | ⟨false, _, _, _, _⟩ => (false, sZero, sZero)
    | ⟨true, sn, sm, cn, cm⟩ =>
      forceSInt (mkS ⟨true, sn, sm, cn, cm⟩) fun sVal =>
      forceSInt (mkC ⟨true, sn, sm, cn, cm⟩) fun cVal =>
      let (vLo, vHi) := trig n dy sVal cVal
      (true, vLo, vHi)

private theorem fastOmDispatch_eq (nExpr dyExpr : Nat)
    (mkU1 mkU2 : Nat → Nat → Nat) (hU : ∀ n dy, mkU1 n dy = mkU2 n dy)
    (mkW1 mkW2 : Nat → Nat) (hW : ∀ u, mkW1 u = mkW2 u)
    (ser1a ser1b ser2a ser2b : Nat → Nat → SInt)
    (hS1 : ∀ u w, ser1a u w = ser1b u w) (hS2 : ∀ u w, ser2a u w = ser2b u w)
    (scExpr : SinCosVal)
    (mkS mkC : SinCosVal → SInt)
    (trig1 trig2 : Nat → Nat → SInt → SInt → SInt × SInt)
    (hT : ∀ n dy s c, trig1 n dy s c = trig2 n dy s c) :
    fastOmDispatch nExpr dyExpr mkU1 mkW1 ser1a ser2a scExpr mkS mkC trig1 =
      (let n := nExpr
       let dy := dyExpr
       if !(Nat.ble (Nat.mul 40 dy) n) then
         let u := mkU2 n dy
         let w := mkW2 u
         (true, ser1b u w, ser2b u w)
       else
         let sc := scExpr
         if !sc.ok then (false, sZero, sZero)
         else
           let sVal := mkS sc
           let cVal := mkC sc
           let (vLo, vHi) := trig2 n dy sVal cVal
           (true, vLo, vHi)) := by
  unfold fastOmDispatch
  rcases scExpr with ⟨_ | _, sn, sm, cn, cm⟩ <;>
    simp only [forceNat_eq, forceSInt_eq, hU, hW, hS1, hS2, hT,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

def fastOmPair25D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  fastOmDispatch
    (Nat.mul rNum t0Num)
    (Nat.mul T_GRID rDen)
    (fun n dy => Nat.div (Nat.shiftLeft (Nat.mul n n) 136) (Nat.mul 2 (Nat.mul dy dy)))
    (fun u => Nat.shiftRight (Nat.mul u u) 136)
    (fastSeriesSingle25D dLo)
    (fastSeriesSingle25D dHi)
    (evalSinCosNat T_GRID rHi t0Num)
    (fun sc => sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL)
    (fun sc => sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL)
    (fastTrigPair25D dLo dHi)

theorem fastOmPair25D_eq (dLo dHi rNum rDen rHi t0Num : Nat) :
    fastOmPair25D dLo dHi rNum rDen rHi t0Num = evalOmPair25D dLo dHi rNum rDen rHi t0Num :=
  fastOmDispatch_eq
    (Nat.mul rNum t0Num)
    (Nat.mul T_GRID rDen)
    (fun n dy => Nat.div (Nat.shiftLeft (Nat.mul n n) 136) (Nat.mul 2 (Nat.mul dy dy)))
    (fun n dy => Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy)))
    (fun n dy => by simp only [shiftLeft_136_eq])
    (fun u => Nat.shiftRight (Nat.mul u u) 136)
    (fun u => Nat.div (Nat.mul u u) B_SER)
    (fun u => shiftRight_136_eq (Nat.mul u u))
    (fastSeriesSingle25D dLo) (evalSeriesEval25D dLo)
    (fastSeriesSingle25D dHi) (evalSeriesEval25D dHi)
    (fastSeriesSingle25D_eq dLo) (fastSeriesSingle25D_eq dHi)
    (evalSinCosNat T_GRID rHi t0Num)
    (fun sc => sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL)
    (fun sc => sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL)
    (fastTrigPair25D dLo dHi) (evalTrigPair25D dLo dHi)
    (fastTrigPair25D_eq dLo dHi)

def fastAccumRadii25D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    let (ok, om23, om25) := fastOmPair25D 23 25 r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero)
    else
      forceSInt (sAdd gAcc (sMul r.alpha om25)) fun gNext =>
      forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 23) (sSub om23 om25))) fun lNext =>
      fastAccumRadii25D t0Num rs gNext lNext

theorem fastAccumRadii25D_eq (t0Num : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt),
      fastAccumRadii25D t0Num rs gAcc lAcc = accumRadiiMidpoint25D t0Num rs gAcc lAcc
  | [], _, _ => rfl
  | r :: rs, gAcc, lAcc => by
    unfold fastAccumRadii25D accumRadiiMidpoint25D
    rw [fastOmPair25D_eq]
    rcases evalOmPair25D 23 25 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om23, om25⟩
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq,
        fastAccumRadii25D_eq t0Num rs]

private theorem congr2_eq {α β γ : Type} (F : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    F a₁ b₁ = F a₂ b₂ := by
  subst ha; subst hb; rfl

def fastMidpointAt25D (cert : GlobalCert25D) (t0Num hNum : Nat) : Bool :=
  checkMidpointWith25D fastOmPair25D fastAccumRadii25D cert t0Num hNum

theorem fastMidpointAt25D_eq (cert : GlobalCert25D) (t0Num hNum : Nat) :
    fastMidpointAt25D cert t0Num hNum = checkMidpointAt25D cert t0Num hNum :=
  congr2_eq
    (fun a b => checkMidpointWith25D a b cert t0Num hNum)
    (funext fun a => funext fun b => funext fun c => funext fun d => funext fun e =>
      funext (fastOmPair25D_eq a b c d e))
    (funext fun t => funext fun rs => funext fun g => funext (fastAccumRadii25D_eq t rs g))

def fastBandChain25D (cert : GlobalCert25D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    fastMidpointAt25D cert (Nat.add cur h) h &&
    forceNat (Nat.add cur (Nat.mul 2 h)) fun nxt =>
    fastBandChain25D cert nxt targetEnd hs

theorem fastBandChain25D_eq (cert : GlobalCert25D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastBandChain25D cert cur targetEnd hs = checkBandChain25D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    simp only [fastBandChain25D, checkBandChain25D, forceNat_eq, fastMidpointAt25D_eq,
      fastBandChain25D_eq cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs]

theorem checkBandChain25D_of_fast {cert : GlobalCert25D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastBandChain25D cert cur targetEnd hs = true) :
    checkBandChain25D cert cur targetEnd hs = true := by
  rwa [← fastBandChain25D_eq]

theorem checkBandChain25D_append (cert : GlobalCert25D) (cur mid targetEnd : Nat)
    (hsFirst hsSecond : List Nat)
    (hFirst : checkBandChain25D cert cur mid hsFirst = true)
    (hSecond : checkBandChain25D cert mid targetEnd hsSecond = true) :
    checkBandChain25D cert cur targetEnd (hsFirst ++ hsSecond) = true := by
  induction hsFirst generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp hFirst
    subst hcm
    exact hSecond
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain25D, Bool.and_eq_true] at hFirst ⊢
    exact ⟨hFirst.1, ih (Nat.add cur (Nat.mul 2 h)) hFirst.2⟩

end TruthMines.UnitDistanceDensity25D
