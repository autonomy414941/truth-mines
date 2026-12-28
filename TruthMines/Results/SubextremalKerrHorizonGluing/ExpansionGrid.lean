module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubstitutionFractions
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeSystem
public import Mathlib.Data.Fin.VecNotation

/-!
# The three substitutions for azimuthal order, spin and latitude
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


/-- The entries of the input are the two helicities and the lapse. -/
structure Data where
  b : ℝ
  m : ℝ
  sub : |b| < 1
  input : Fin 3 → A

abbrev Size := ℕ × ℕ × ℕ × ℕ
abbrev Num := Number Size

/- The sizes affect computation only. Every identity has its own checked
upper bound, so that insufficient spacing results in a failed check. -/
def bm : ℕ := 2^128
def bb : ℕ := 2^768
def bz : ℕ := 2^49152

def grid (e : Data) : Plane A Size where
  test := Substitution.extend (Substitution.extend
    (Substitution.extend (integers A) (C e.m) bm) (C e.b) bb) Z bz
  i := C Complex.I
  sq := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

def int (n : ℤ) : Num := ⟨n, 0, n.natAbs, n.natAbs, n.natAbs, 0⟩
def az : Num := ⟨bm, 0, bm, bm, 1, 1⟩
def rot : Num := ⟨bb, 0, bb, 1, 1, 1⟩
def lat : Num := ⟨bz, 0, 1, 1, 1, 1⟩

lemma match_int (e : Data) (n : ℤ) : Matches (grid e) (n:A) (int n) :=
  Matches.real (lift_digit bz (lift_digit bb (lift_digit bm
    (T := integers A) (j := 0) (a := n) (x := (n:A)) rfl)))

lemma match_az (e : Data) : Matches (grid e) (C e.m) az :=
  Matches.real (lift_digit bz (lift_digit bb (variable_digit (integers A) (C e.m) bm)))

lemma match_rot (e : Data) : Matches (grid e) (C e.b) rot :=
  Matches.real (lift_digit bz (variable_digit _ (C e.b) bb))

lemma match_lat (e : Data) : Matches (grid e) Z lat :=
  Matches.real (variable_digit _ Z bz)

def slots (rot lat : Num) : Factors Size :=
  ![int 2, int 3, 1 + rot*rot, 1 - rot*rot, 1 - lat*lat,
    1 + Number.imag*rot*lat, 1 + Number.imag*(-rot)*lat]

def denominators := slots rot lat

def factors (e : Data) : Slot → A :=
  ![2, 3, 1 + C e.b * C e.b, 1 - C e.b * C e.b, radial, T e.b, T (-e.b)]

lemma match_slots (e : Data) (r z : Num)
    (hr : Matches (grid e) (C e.b) r) (hz : Matches (grid e) Z z) (i : Slot) :
    Matches (grid e) (factors e i) (slots r z i) := by
  have h₁ := Matches.one (grid e)
  have hi : Matches (grid e) (C Complex.I) Number.imag := Matches.imag _
  fin_cases i
  · simpa using! match_int e 2
  · simpa using! match_int e 3
  · exact h₁.add (hr.mul hr)
  · exact h₁.sub (hr.mul hr)
  · exact h₁.sub (hz.mul hz)
  · change Matches _ (T e.b) _
    rw [T, spin, map_mul]
    exact h₁.add ((hi.mul hr).mul hz)
  · change Matches _ (T (-e.b)) _
    rw [T, spin, Complex.ofReal_neg, map_mul, map_neg]
    exact h₁.add ((hi.mul hr.neg).mul hz)

lemma unit_of_nonzero {p : A} (h : Nonzero p) : IsUnit p :=
  ⟨Units.mkOfMulEqOne p _ (recip_cancel h), rfl⟩

lemma unit_factor (e : Data) (i : Slot) : IsUnit (factors e i) := by
  have hd : 0 < 1-e.b*e.b := by nlinarith [(abs_lt.mp e.sub).1, (abs_lt.mp e.sub).2]
  have hh : 0 < 1+e.b*e.b := by nlinarith [sq_nonneg e.b]
  fin_cases i
  · apply unit_of_nonzero
    intro z
    change ev z 2 ≠ 0
    rw [map_ofNat]
    norm_num
  · apply unit_of_nonzero
    intro z
    change ev z 3 ≠ 0
    rw [map_ofNat]
    norm_num
  · apply unit_of_nonzero
    intro z
    change ev z (1+C e.b*C e.b) ≠ 0
    simpa using Complex.ofReal_ne_zero.mpr hh.ne'
  · apply unit_of_nonzero
    intro z
    change ev z (1-C e.b*C e.b) ≠ 0
    simpa using Complex.ofReal_ne_zero.mpr hd.ne'
  · exact unit_of_nonzero radial_ne
  · exact unit_of_nonzero (T_ne e.b)
  · exact unit_of_nonzero (T_ne (-e.b))

def basis (e : Data) : Basis (grid e) denominators :=
  ⟨factors e, unit_factor e, match_slots e rot lat (match_rot e) (match_lat e)⟩

end TruthMines.SubextremalKerrHorizonGluing.Expansion
