module

public import TruthMines.BiquadraticDicksonK3.SampleTraces
public import TruthMines.BiquadraticDicksonK3.PowerTraces
public import TruthMines.BiquadraticDicksonK3.LocalRoots
import Mathlib.Tactic.NormNum.Prime

/-!
# Local evaluation of the two pairs of discriminants

For p=41 the first discriminant has 449-adic valuation one and
the other is a nonsquare unit. For p=281 both are square units.
A second evaluation in the 31-adics distinguishes the global
square classes for the latter pair.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open PadicInt

scoped instance prime449 : Fact (Nat.Prime 449) := ⟨by norm_num⟩
scoped instance prime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

def Coordinates.disc {R : Type*} [CommRing R] (v : Coordinates) (p : ℕ) (x y : R) :=
  delta (v.atPoint x y) (2*p)

theorem map_disc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Coordinates) (p : ℕ) (x y : R) :
    f (v.disc p x y) = v.disc p (f x) (f y) := by
  simp [Coordinates.disc, delta, Coordinates.atPoint, map_ofNat]

theorem coe2 {l : ℕ} [Fact l.Prime] :
    (↑(2 : ℤ_[l]) : ℚ_[l]) = 2 := by
  simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := l) 2)

theorem coe4 {l : ℕ} [Fact l.Prime] :
    (↑(4 : ℤ_[l]) : ℚ_[l]) = 4 := by
  simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := l) 4)

theorem coe5 {l : ℕ} [Fact l.Prime] :
    (↑(5 : ℤ_[l]) : ℚ_[l]) = 5 := by
  simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := l) 5)

theorem cast_disc {l : ℕ} [Fact l.Prime] (v : Coordinates) (p : ℕ) (x y : ℤ_[l]) :
    (↑(v.disc p x y : ℤ_[l]) : ℚ_[l]) = v.disc p (x : ℚ_[l]) (y : ℚ_[l]) := by
  simp [Coordinates.disc, delta, Coordinates.atPoint]
  rw [coe4, coe2]


theorem unit_nonsquare {l : ℕ} [Fact l.Prime] {a : ℤ_[l]} (h : ¬IsSquare (toZMod a)) :
    ¬IsSquare (a : ℚ_[l]) := fun he => h (IsSquare.map toZMod (square_integral he))

theorem square_unit {l : ℕ} [Fact l.Prime] {a : ℤ_[l]} (s : ℕ)
    (he : (s : ZMod l)^2 = toZMod a) (hu : 2 * (s : ZMod l) ≠ 0) :
    IsSquare (a : ℚ_[l]) := by
  obtain ⟨x,hx,-⟩ := lift_square a s (by rw [map_natCast]; exact he)
    (by rw [map_natCast]; exact hu)
  exact ⟨x, by rw [← hx, sq, PadicInt.coe_mul]⟩

/-- Fix one embedding by two explicit lifts, congruent modulo 449². -/
structure Place449 (x y : ℤ_[449]) : Prop where
  sqx : x^2 = 2
  sqy : y^2 = 5
  rx : toZMod x = 419
  ry : toZMod y = 118
  sx : toZModPow 2 x = 6705
  sy : toZModPow 2 y = 77795

theorem lift449 : ∃ x y : ℤ_[449], Place449 x y := by
  obtain ⟨x,hx,rx,sx⟩ := lift_square_two (p := 449) 2 6705
    (by simp only [map_ofNat]; decide +kernel) (by rw [map_ofNat]; decide +kernel)
    (by simp only [map_ofNat]; decide +kernel)
  obtain ⟨y,hy,ry,sy⟩ := lift_square_two (p := 449) 5 77795
    (by simp only [map_ofNat]; decide +kernel) (by rw [map_ofNat]; decide +kernel)
    (by simp only [map_ofNat]; decide +kernel)
  rw [map_ofNat] at rx ry sx sy
  exact ⟨x,y,hx,hy,rx.trans (by decide +kernel),ry.trans (by decide +kernel),sx,sy⟩

theorem Place449.independent {x y : ℤ_[449]} (h : Place449 x y) :
    let A := first41.disc 41 (x : ℚ_[449]) (y : ℚ_[449])
    let B := second41.disc 41 (x : ℚ_[449]) (y : ℚ_[449])
    ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) := by
  dsimp only
  rw [← cast_disc, ← cast_disc, ← PadicInt.coe_mul]
  have e : toZMod (first41.disc 41 x y) = 0 := by
    rw [map_disc, h.rx, h.ry]
    decide +kernel
  refine ⟨valuation_one e ?_, unit_nonsquare ?_, valuation_one ?_ ?_⟩
  · rw [map_disc, h.sx, h.sy]
    decide +kernel
  · rw [map_disc, h.rx, h.ry]
    rintro ⟨u, hu⟩
    exact (show ∀ v : ZMod 449, second41.disc 41 419 118 ≠ v*v by decide +kernel) u hu
  · rw [map_mul, e, zero_mul]
  · rw [map_mul, map_disc, map_disc, h.sx, h.sy]
    decide +kernel

theorem Place449.split {x y : ℤ_[449]} (h : Place449 x y) :
    IsSquare (first281.disc 281 (x : ℚ_[449]) (y : ℚ_[449])) ∧
    IsSquare (second281.disc 281 (x : ℚ_[449]) (y : ℚ_[449])) := by
  rw [← cast_disc, ← cast_disc]
  refine ⟨square_unit (l := 449) 10 ?_ (by decide +kernel), square_unit (l := 449) 204 ?_ (by decide +kernel)⟩ <;>
    rw [map_disc, h.rx, h.ry] <;> decide +kernel

theorem distinguish31 : ∃ x y : ℚ_[31], x^2 = 2 ∧ y^2 = 5 ∧
    ¬IsSquare (first281.disc 281 x y) ∧ IsSquare (second281.disc 281 x y) := by
  obtain ⟨x,hx,rx⟩ := lift_square (p := 31) 2 8
    (by simp only [map_ofNat]; decide +kernel) (by rw [map_ofNat]; decide +kernel)
  obtain ⟨y,hy,ry⟩ := lift_square (p := 31) 5 6
    (by simp only [map_ofNat]; decide +kernel) (by rw [map_ofNat]; decide +kernel)
  rw [map_ofNat] at rx ry
  refine ⟨x,y,by rw [← PadicInt.coe_pow, hx]; exact coe2,
    by rw [← PadicInt.coe_pow, hy]; exact coe5,?_⟩
  rw [← cast_disc, ← cast_disc]
  refine ⟨unit_nonsquare ?_,square_unit (l := 31) 6 ?_ (by decide +kernel)⟩
  · rw [map_disc, rx, ry]
    rintro ⟨u, hu⟩
    exact (show ∀ v : ZMod 31, first281.disc 281 8 6 ≠ v*v by decide +kernel) u hu
  · rw [map_disc, rx, ry]
    decide +kernel

end Sample


end TruthMines.BiquadraticDicksonK3
