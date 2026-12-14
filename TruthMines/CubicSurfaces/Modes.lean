import TruthMines.CubicSurfaces.Ordinary

/-! # A finite family of logarithmic coordinate systems -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- The extra mode uses the common residue class. -/
abbrev Mode (m : ℕ) := Option (Fin m → Fin 4)

variable {L : Type} [Field L] {m : ℕ} [NeZero m] {F : Form}
  {z : Slot m → L} {c : Fin m → L}

def linear (z : Slot m → L) (i : Fin m) :=
  z (some (i,0)) + z none * z (some (i,1))

def shear (z : Slot m → L) (i : Fin m) :=
  if i = 0 then z (some (i,0)) else linear z i - linear z 0

def pair (z : Slot m → L) (c : Fin m → L) (i : Fin m) : Mode m → Fin 2 → L
  | none => ![shear z i,z (some (i,1))]
  | some k => ordinary (k i) (lift z c i)

def localJac (F : Form) (z : Slot m → L) (c : Fin m → L) (i : Fin m) : Mode m → L
  | none => grad F z c i 2 / (shear z i * z (some (i,1)))
  | some k => ratio (k i) (lift z c i) (grad F z c i)

def functions (z : Slot m → L) (c : Fin m → L) (a : Mode m) : Slot m → L
  | none => z none
  | some (i,j) => pair z c i a j

def jac (F : Form) (z : Slot m → L) (c : Fin m → L) (a : Mode m) :=
  (z none)⁻¹ * ∏ i, localJac F z c i a / grad F z c i 2

def Valid (F : Form) (z : Slot m → L) (c : Fin m → L) : Mode m → Prop
  | none => True
  | some k => ∀ i, grad F z c i (k i) ≠ 0

variable [CharZero L]

lemma Model.available (s : Model F z c) (hs : ∀ i, shear z i ≠ 0) {a : Mode m}
    (ha : Valid F z c a) :
    (∀ j, functions z c a j ≠ 0) ∧ jac F z c a ≠ 0 := by
  have hn := s.basis.1.ne_zero
  have h0 (i) : lift z c i 0 ≠ 0 := hn _
  have h1 (i) : lift z c i 1 ≠ 0 := hn _
  constructor
  · rintro (_|⟨i,j⟩)
    · exact hn none
    cases a with
    | none =>
      fin_cases j
      · exact hs i
      · exact hn (some (i,1))
    | some k => exact ordinary_ne (h0 i) (h1 i) (s.nz i) _ _
  · refine mul_ne_zero (inv_ne_zero (hn none)) (prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero ?_ (s.regular i))
    cases a with
    | none => exact div_ne_zero (s.regular i) (mul_ne_zero (hs i) (hn _))
    | some k => exact ratio_ne (h0 i) (h1 i) (s.nz i) (ha i)

end CubicSurfaces
