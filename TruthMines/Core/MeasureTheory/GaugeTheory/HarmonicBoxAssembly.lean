module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBoxSpectrum

/-!
# Assembly of the charged plane form

The four oriented slots are bottom, right, top, left. At angle π/4 the four
transport multipliers are 1, 1, −i^(x+1), −i. Slot pairs in forward order
have coefficient 1−i and in reverse order 1+i. Doubling the 24 indices by
the real and imaginary basis directions gives the real matrix.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Spectrum

/-- An active edge has two incident faces. The tuple gives horizontal and
vertical face coordinates, slot number and transport exponent modulo four. -/
structure Slot where
  x : ℕ
  y : ℕ
  slot : ℕ
  phase : ℕ

def incidence (i : I) : Slot × Slot :=
  let k := i.val % 24
  let p := i.val / 24
  if k < 12 then
    let x := k/3
    let y := k%3
    (⟨x,y+1,0,p⟩, ⟨x,y,2,(p+x+3)%4⟩)
  else
    let x := (k-12)/4
    let y := k%4
    (⟨x,y,1,p⟩, ⟨x+1,y,3,(p+3)%4⟩)

/-- Real part of the slot-pair coefficient after the relative phase. -/
def term (a b : Slot) : ℤ :=
  if a.x == b.x && a.y == b.y then
    let s : ℤ := if a.slot < b.slot then 1 else if b.slot < a.slot then -1 else 0
    match (b.phase+4-a.phase)%4 with
    | 0 => 1
    | 1 => s
    | 2 => -1
    | _ => -s
  else 0

def assembled (i j : I) : ℤ :=
  let a := incidence i
  let b := incidence j
  term a.1 b.1 + term a.1 b.2 + term a.2 b.1 + term a.2 b.2

theorem assembly : ∀ i j, assembled i j = get (row plane i) j := by decide +kernel

noncomputable def shifted (n : ℕ) (x : I → ℝ) : ℝ :=
  (∑ i, ∑ j, x i * ((assembled i j : ℝ) * x j)) +
    n * (2*Real.sqrt 2 - 2) * (∑ i, x i ^ 2)

/-- The lowest transverse mode has different signs for two and three
transverse axes. Both bounds use the same signed plaquette assembly. -/
theorem dimension_test : shifted 2 witness < 0 ∧
    ∀ x, (3/50) * (∑ i, x i ^ 2) ≤ shifted 3 x := by
  simp only [shifted, assembly, Nat.cast_ofNat]
  exact ⟨four_negative, five_lower⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Spectrum
