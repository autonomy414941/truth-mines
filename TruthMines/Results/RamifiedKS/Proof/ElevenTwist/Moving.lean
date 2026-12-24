module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients
public import Mathlib.Tactic.Module

/-!
# Simultaneous orthogonal variation of the second and fourth axes

Put ρ = √5, μ = 120 + 63ρ, and J = 1 + 126ρ t².
The new pair is J Y + 44 t Z and J Z + (μ/11)t Y.
Their norms are multiplied by the same rational height and
orthogonality persists. Multiplication by 33 on the fourth axis
clears the denominator.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def leftOne : Rect 8 6 := Entries.read 8 6
  [[0, 0, -44, 220, 0, 0],
   [0, 0, 88, 0, 0, 0],
   [0, 0, 132, 44, 0, 0],
   [0, 0, 88, 352, 0, 0],
   [0, 0, 220, -132, 0, 0],
   [0, 0, 44, 484, 0, 0],
   [0, 0, 132, -220, 0, 0],
   [0, 0, -44, 220, 0, 0]]

def leftTwo : Rect 8 6 := Entries.read 8 6
  [[0, 0, 6174, 4410, 0, 0],
   [0, 0, 5292, 17640, 0, 0],
   [0, 0, -11088, 0, 0, 0],
   [0, 0, -5544, -27720, 0, 0],
   [0, 0, 252, 10080, 0, 0],
   [0, 0, 5166, 5670, 0, 0],
   [0, 0, 5040, -34020, 0, 0],
   [0, 0, -14490, -4410, 0, 0]]

def rightOne : Rect 8 6 := Entries.read 8 6
  [[0, 0, 0, 0, 11781, 24255],
   [0, 0, 0, 0, 18018, 41580],
   [0, 0, 0, 0, -16632, -31680],
   [0, 0, 0, 0, -24156, -57420],
   [0, 0, 0, 0, 6138, 15840],
   [0, 0, 0, 0, 10989, 23265],
   [0, 0, 0, 0, -11880, -36630],
   [0, 0, 0, 0, -24255, -48015]]

def rightTwo : Rect 8 6 := Entries.read 8 6
  [[0, 0, 0, 0, 20790, -20790],
   [0, 0, 0, 0, 0, 41580],
   [0, 0, 0, 0, 4158, 62370],
   [0, 0, 0, 0, 33264, 41580],
   [0, 0, 0, 0, -12474, 103950],
   [0, 0, 0, 0, 45738, 20790],
   [0, 0, 0, 0, -20790, 62370],
   [0, 0, 0, 0, 20790, -20790]]

def poly (x y z : Rect 8 6) (s : ℤ) := x + s • y + s^2 • z

def leftPart (t : ℕ) := poly origin leftOne leftTwo t
def rightPart (t : ℕ) := poly variation rightOne rightTwo t

def moving (t n : ℕ) := leftPart t + (n : ℤ) • rightPart t

private theorem expand (q : Sq 8) (x y z u v w : Rect 8 6) (s : ℤ) :
    (poly x y z s)ᵀ * q * poly u v w s =
      xᵀ*q*u + s • (xᵀ*q*v + yᵀ*q*u) +
        s^2 • (xᵀ*q*w + yᵀ*q*v + zᵀ*q*u) +
        s^3 • (yᵀ*q*w + zᵀ*q*v) + s^4 • (zᵀ*q*w) := by
  simp only [poly,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul]
  module

structure Moves (q : Sq 8) (x y z : Rect 8 6) (G H : Sq 6) : Prop where
  constant : xᵀ*q*x = G
  linear : xᵀ*q*y + yᵀ*q*x = 0
  quadratic : xᵀ*q*z + yᵀ*q*y + zᵀ*q*x = (-480 : ℤ) • H
  cubic : yᵀ*q*z + zᵀ*q*y = 0
  fourth : zᵀ*q*z = (79380 : ℤ) • H

theorem Moves.norm {q : Sq 8} {x y z : Rect 8 6} {G H : Sq 6} (e : Moves q x y z G H)
    (t : ℕ) :
    (poly x y z t)ᵀ * q * poly x y z t = G + ((height t : ℤ)-1) • H := by
  rw [expand,e.constant,e.linear,e.quadratic,e.cubic,e.fourth,height_eq]
  module

structure Together (q : Sq 8) : Prop where
  constant : originᵀ*q*variation = 0
  linear : originᵀ*q*rightOne + leftOneᵀ*q*variation = 0
  quadratic : originᵀ*q*rightTwo + leftOneᵀ*q*rightOne + leftTwoᵀ*q*variation = 0
  cubic : leftOneᵀ*q*rightTwo + leftTwoᵀ*q*rightOne = 0
  fourth : leftTwoᵀ*q*rightTwo = 0

theorem moving_gram {q : Sq 8} {G H L : Sq 6} (hs : qᵀ = q)
    (hl : Moves q origin leftOne leftTwo G H)
    (hr : Moves q variation rightOne rightTwo L L) (e : Together q) (t n : ℕ) :
    (moving t n)ᵀ * q * moving t n =
      G + ((height t : ℤ)-1) • H + (↑(n^2 * height t) : ℤ) • L := by
  have h₁ : (leftPart t)ᵀ * q * rightPart t = 0 := by
    rw [leftPart,rightPart,expand,e.constant,e.linear,e.quadratic,e.cubic,e.fourth]
    simp
  have h₂ : (rightPart t)ᵀ * q * leftPart t = 0 := by
    rw [← transpose_zero,← h₁,transpose_mul,transpose_mul,transpose_transpose,
      hs,Matrix.mul_assoc]
  have hl' : (leftPart t)ᵀ*q*leftPart t = _ := hl.norm t
  have hr' : (rightPart t)ᵀ*q*rightPart t = _ := hr.norm t
  rw [moving, transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, hl', hr', h₁, h₂, smul_zero, add_zero, zero_add]
  push_cast
  module

end Pencil

end Bend

end

end TruthMines.ElevenTwist
