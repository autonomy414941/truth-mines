module

public import TruthMines.Results.UnitDistanceDensity7D.IntervalChecker

/-!
# Collinear triples for the seven-dimensional density bound

Each pair of positive gaps `i, j` gives the points `0, i/75, (i+j)/75` with signs
`+1, -1, +1`. Its contribution to the dual profile, before multiplication by the weight, is
`Ω₇(it/75) + Ω₇(jt/75) - Ω₇((i+j)t/75) - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

/-- A collinear triple with the radius indices of its two gaps and their sum. -/
def triple (i j weight left right total : Nat) : RawPlanarCut where
  arity := 3
  coordDen := 75
  pts := [(sZero, sZero), (sOfNat i, sZero), (sOfNat (Nat.add i j), sZero)]
  bs := [sOfNat 1, ⟨true, 1⟩, sOfNat 1]
  weightNum := weight
  distIdxMat := [[0, left, total], [left, 0, right], [total, right, 0]]

def cert7DCuts : List RawPlanarCut := [
  triple 1 14 1019133143 1 14 15,
  triple 2 13 1081156846 2 13 15,
  triple 3 12 1013046026 3 12 15,
  triple 4 12 1114163908 4 12 16,
  triple 5 11 1009125057 5 11 16,
  triple 6 10 1101968715 6 10 16,
  triple 7 9 713811517 7 9 16,
  triple 8 8 193998694 8 8 16,
  triple 7 10 533092191 7 10 17,
  triple 8 9 820172506 8 9 17
]

def cert7DRadii : List RationalRadius := [
  ⟨1, 75, 3752999689475, ⟨false, 2038266286⟩⟩,
  ⟨2, 75, 7505999378950, ⟨false, 2162313692⟩⟩,
  ⟨1, 25, 11258999068426, ⟨false, 2026092052⟩⟩,
  ⟨4, 75, 15011998757901, ⟨false, 2228327816⟩⟩,
  ⟨1, 15, 18764998447377, ⟨false, 2018250114⟩⟩,
  ⟨2, 25, 22517998136852, ⟨false, 2203937430⟩⟩,
  ⟨7, 75, 26270997826327, ⟨false, 2493807416⟩⟩,
  ⟨8, 75, 30023997515803, ⟨false, 2416339788⟩⟩,
  ⟨3, 25, 33776997205278, ⟨false, 3067968046⟩⟩,
  ⟨2, 15, 37529996894754, ⟨false, 3270121812⟩⟩,
  ⟨11, 75, 41282996584229, ⟨false, 2018250114⟩⟩,
  ⟨4, 25, 45035996273704, ⟨false, 4254419868⟩⟩,
  ⟨13, 75, 48788995963180, ⟨false, 2162313692⟩⟩,
  ⟨14, 75, 52541995652655, ⟨false, 2038266286⟩⟩,
  ⟨1, 5, 56294995342131, ⟨true, 6226672030⟩⟩,
  ⟨16, 75, 60047995031606, ⟨true, 8266135782⟩⟩,
  ⟨17, 75, 63800994721082, ⟨true, 2706529394⟩⟩,
  ⟨1, 1, 281474976710656, ⟨false, 2295060034268⟩⟩
]

/-- Rational witness for `m₁(ℝ⁷) ≤ 1143 / 125000`. -/
def cert7DGlobal : GlobalCert7D where
  bBoundNum := 9144000000
  c7 := ⟨false, 1147530017134⟩
  c5 := ⟨true, 389349374282⟩
  c3 := ⟨false, 232676056265⟩
  z0_2 := 1088662794
  mQuadUb := 319449900239
  errG := 439813973888480
  errL := 5155253649146062
  tTail := 512
  cuts := cert7DCuts
  rads := cert7DRadii

theorem cert7DGlobal_valid : checkGlobalCert7D cert7DGlobal = true := by
  decide +kernel

/-- Join separately checked lists of half-widths at their common endpoint.
This lets the kernel check a long band in smaller pieces. -/
theorem checkBandChain_append {cert : GlobalCert7D} {a b c : Nat} {xs ys : List Nat}
    (hx : checkBandChain cert a b xs = true) (hy : checkBandChain cert b c ys = true) :
    checkBandChain cert a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    have hab : a = b := Nat.eq_of_beq_eq_true hx
    subst a
    exact hy
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

end TruthMines.Results.UnitDistanceDensity7D
