module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace TruthMines.WeakRelay

open Matrix

/-- Coefficients against independent standard normals, in order
old pair, fresh common, private, relay noises, destination noises. -/
abbrev Form := Fin 8 → ℝ
abbrev Pair := Fin 2 → Form

def basis (j : Fin 8) : Form := fun i => if i = j then 1 else 0
def varG (x : Form) := x ⬝ᵥ x
def gram (x : Pair) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => x i ⬝ᵥ x j

/-- Conditional residual after revealing a prefix of independent inputs. -/
def tailForm (n : ℕ) (x : Form) : Form := fun i => if i.val < n then 0 else x i
def residual (n : ℕ) (x : Pair) : Pair := fun j => tailForm n (x j)
def volume (n : ℕ) (x : Pair) := (gram (residual n x)).det

structure Code where
  beam : ℝ
  fresh : ℝ
  forward : ℝ
  repeatGain : ℝ

namespace Code
variable (D : Code)

def source : Pair :=
  ![D.beam • basis 0 + D.fresh • (basis 2 + basis 3),
    D.beam • basis 1 + D.fresh • (basis 3 - basis 2)]

def heard : Pair := ![D.source 0 + basis 4, D.source 1 + basis 5]

/-- At time two the relay knows its previous observation and its own old pair. -/
def relay : Pair :=
  ![D.forward • basis 0,
    D.forward • basis 1 + D.repeatGain • (D.heard 0 - D.beam • basis 0)]

def dest : Pair :=
  ![D.source 0 + D.relay 0 + basis 6, D.source 1 + D.relay 1 + basis 7]

def feasible (s t : ℝ) : Prop :=
  (∀ i, varG (D.source i) ≤ s) ∧ (∀ i, varG (D.relay i) ≤ t)

/-- Two-letter Gaussian partial decode-forward. Natural logarithms give
nats per original use. Conditioning on the first two variables fixes the
old pair, on three adds the common layer, and on four adds the source. -/
def joint := volume 0 D.dest / volume 4 D.dest
def splitRateRatio :=
  (volume 2 D.heard / volume 3 D.heard) * (volume 3 D.dest / volume 4 D.dest)
def rate := min (Real.log D.joint / 4) (Real.log D.splitRateRatio / 4)

def p := 2 * D.fresh^2
def q := (D.beam + D.forward)^2 + D.p + 1

end Code

end TruthMines.WeakRelay
