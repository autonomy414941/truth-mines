module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Statements for the Three-Quarter Power Law in the Gaussian Relay Channel

Declares the two-letter Gaussian partial decode-forward signals and rate (`Code`,
`Code.feasible`, `Code.rate`), the direct transmission rate (`direct`), the EGGN outer
region (`secular`, `Outer`), and the matching `t^(3/4)` sandwich (`Claim.three_quarters`).
-/

@[expose] public noncomputable section

open Filter Matrix Topology

namespace TruthMines.Results.WeakRelay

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

end Code

def direct (s : ℝ) := Real.log (1 + s) / 2

/-- Natural-log rate region from the destination cut and the auxiliary
receiver bound. The parameter x is the correlation times √s. The
quadratic is (22) in El Gamal, Gohari and Nair at S₁₂ = S₁₃ = s. -/
def secular (s t x L : ℝ) :=
  (1 + s) * L ^ 2 - (t * (s - x ^ 2) + s + t + s + 2 + 2 * x * Real.sqrt t) * L +
    (1 + s + t + 2 * x * Real.sqrt t)

def Outer (s t R : ℝ) : Prop :=
  ∃ x L : ℝ, x ^ 2 ≤ s ∧ 0 < L ∧ secular s t x L = 0 ∧
    R ≤ Real.log (1 + s + t + 2 * x * Real.sqrt t) / 2 ∧
    R ≤ Real.log ((1 + s - x ^ 2) * L) / 2

/-- At each fixed positive source SNR and equal source links, a feasible
two-letter partial decode-forward rate and the entire converse region have
matching order t^(3/4) above the direct rate as relay power t decreases to zero. -/
def Claim.three_quarters : Prop :=
  ∀ {s : ℝ}, 0 < s →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∃ D : Code, D.feasible s t ∧ 0 < D.fresh ∧ Outer s t D.rate ∧
        direct s + c * t ^ ((3 : ℝ) / 4) ≤ D.rate) ∧
      ∀ R, Outer s t R → R ≤ direct s + C * t ^ ((3 : ℝ) / 4)

end TruthMines.Results.WeakRelay
