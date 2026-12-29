module

public import TruthMines.Results.UnitDistanceDensity11D.IntervalChecker

/-!
# Asymmetric collinear triples for the eleven-dimensional density bound

Each pair of positive gaps `i, j` gives the points `0, i/128, (i+j)/128` with signs
`+1, -1, +1`. Its contribution to the dual profile, before multiplication by the weight, is
`Ω₁₁(it/128) + Ω₁₁(jt/128) - Ω₁₁((i+j)t/128) - 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

/-- A collinear triple with the radius indices of its two gaps and their sum. -/
def triple (i j weight left right total : Nat) : RawPlanarCut where
  arity := 3
  coordDen := 128
  pts := [(sZero, sZero), (sOfNat i, sZero), (sOfNat (Nat.add i j), sZero)]
  bs := [sOfNat 1, ⟨true, 1⟩, sOfNat 1]
  weightNum := weight
  distIdxMat := [[0, left, total], [left, 0, right], [total, right, 0]]

/-- Rational witness for `m₁(ℝ¹¹) ≤ 2663 / 4000000`. -/
def cert11DGlobal : GlobalCert11D where
  bBoundNum := 665750000
  c11 := ⟨false, 1255528937397⟩
  c9 := ⟨true, 1236802212782⟩
  c7 := ⟨false, 1115462989178⟩
  c5 := ⟨true, 171493159890⟩
  c3 := ⟨false, 36637698221⟩
  z0_2 := 75133158
  mQuadUb := 457426682970
  mDecayC2 := 715402993773004
  errG := 463328325567572
  errL := 7919986428448382
  tTail := 1146
  cuts := [
    triple 1 17 73516823 1 13 14,
    triple 2 17 73790657 2 13 15,
    triple 3 16 71951504 3 12 15,
    triple 4 15 67220895 4 11 15,
    triple 9 10 20651261 7 8 15,
    triple 5 15 92178575 5 11 16,
    triple 7 13 170798837 6 10 16,
    triple 9 11 58074869 7 9 16
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 147033646⟩⟩,
    ⟨1, 64, 4398046511104, ⟨false, 147581314⟩⟩,
    ⟨3, 128, 6597069766656, ⟨false, 143903008⟩⟩,
    ⟨1, 32, 8796093022208, ⟨false, 134441790⟩⟩,
    ⟨5, 128, 10995116277760, ⟨false, 184357150⟩⟩,
    ⟨7, 128, 15393162788864, ⟨false, 341597674⟩⟩,
    ⟨9, 128, 19791209299968, ⟨false, 157452260⟩⟩,
    ⟨5, 64, 21990232555520, ⟨false, 41302522⟩⟩,
    ⟨11, 128, 24189255811072, ⟨false, 116149738⟩⟩,
    ⟨13, 128, 28587302322176, ⟨false, 341597674⟩⟩,
    ⟨15, 128, 32985348833280, ⟨false, 318798940⟩⟩,
    ⟨1, 8, 35184372088832, ⟨false, 143903008⟩⟩,
    ⟨17, 128, 37383395344384, ⟨false, 294614960⟩⟩,
    ⟨9, 64, 39582418599936, ⟨true, 147033646⟩⟩,
    ⟨19, 128, 41781441855488, ⟨true, 467228634⟩⟩,
    ⟨5, 32, 43980465111040, ⟨true, 642104562⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2511057874794⟩⟩
  ]

theorem cert11DGlobal_valid : checkGlobalCert11D cert11DGlobal = true := by
  decide +kernel

end TruthMines.Results.UnitDistanceDensity11D
