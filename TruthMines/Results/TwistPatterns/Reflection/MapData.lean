-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Map, UBound, TBound.lean. Generalized to polar deformations of the prime traces.
module

public import TruthMines.Results.TwistPatterns.Reflection.Boundary

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

structure Data (ι : Type*) [DecidableEq ι] where
  P : Params
  X : Chars ι
  Γ : GammaData P X
  CH : ℝ
  CH_nonneg : 0 ≤ CH
  K : Kernel X (3 / 4 - P.θ) CH
  S : Local P
  u : Nat.Primes → ℝ
  u_le : ∀ p : Nat.Primes, |u p| ≤ P.ts / 8 * (Real.log p * (p : ℝ) ^ (P.θ - 1 / 2))
  /-- Regular part of the prescribed linear term after removal of its divisor. -/
  Lin : ι → ℂ → ℂ
  lin_conj : ∀ i z, (-1 / 8 - P.θ / 2) ≤ z.re → conj (Lin i z) = Lin (X.bar i) (conj z)
  lin_diff : ∀ i, DifferentiableOn ℂ (Lin i) {z | -1 / 8 - P.θ / 2 < z.re}
  lin_le : ∀ i z, -1 / 8 - P.θ / 2 ≤ z.re →
    ‖Lin i z‖ ≤ P.r * ((1 / 4 - P.θ) / 4) / 12 * (Real.log (X.q i * (2 + |z.im|)) + 1)

namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def tCint (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) : ℂ :=
  conj (A.X.val ν p) * (2 * Real.pi : ℂ)⁻¹ *
    (A.Γ.fb Dp Dm ν t * (p : ℂ) ^ pt A.P.θ t - A.Γ.fb Dp Dm (A.X.bar ν) t * (p : ℂ) ^ (-pt A.P.θ t))

def tC (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℂ :=
  ((Real.log p / Real.sqrt p : ℝ) : ℂ) * ∑' ν, ∫ t, A.tCint Dp Dm p ν t

def tr (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℝ := (A.tC Dp Dm p).re

def trace (Dp Dm : ι → ℝ → ℂ) (p : Nat.Primes) : ℝ := A.tr Dp Dm p + A.u p

def Uterm (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  (A.S.s p (k + 2) (T p) : ℂ) * A.X.val i p ^ (k + 2) *
    (p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z))) / ((k : ℂ) + 2)

def U (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) : ℂ := ∑' p : Nat.Primes, ∑' k : ℕ, A.Uterm T i z p k

def rawLin (i : ι) (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))

def Iint (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) (ν : ι) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb Dp Dm ν t * A.K.H i ν (1 + z - pt A.P.θ t) -
    A.Γ.fb Dp Dm (A.X.bar ν) t * A.K.H i ν (1 + z + pt A.P.θ t))

def Int (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) : ℂ := ∑' ν, ∫ t, A.Iint Dp Dm i z ν t

def T (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  A.U (A.trace Dp Dm) i z + A.Lin i z + A.Int Dp Dm i z

end Data
end TruthMines.Results.TwistPatterns.Reflection
open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def a : ℝ := 3 / 8 - A.P.θ / 2

def ρ : ℝ := (2 : ℝ) ^ (-A.a)

def w (p : Nat.Primes) : ℝ := (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))

def v (k : ℕ) : ℝ := ((k : ℝ) + 3) ^ A.P.CL * A.ρ ^ k

def Wsum : ℝ := ∑' p, A.w p

def Vsum : ℝ := ∑' k, A.v k

def CU : ℝ := 4 * (1 + A.P.CL) * A.Wsum * A.Vsum

def lo : ℝ := -1 / 8 - A.P.θ / 2

end Data
end TruthMines.Results.TwistPatterns.Reflection
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def rc : ℝ := (1 / 4 - A.P.θ) / 4

def c1 : ℝ := A.CU

def cη : ℝ := 2 * A.CH / Real.pi * A.Γ.η + A.P.r * A.rc / 12

structure Small : Prop where
  ℓ_big : ∀ i t, 2 * A.c1 / (A.P.r * A.rc) ≤ A.Γ.ℓ i t
  ℓ_big' : ∀ i t, 8 * Real.log 2 / A.P.θ ≤ A.Γ.ℓ i t
  η_small1 : A.cη ≤ A.P.r * A.rc / 6
  η_small2 : 4 / Real.pi * A.Γ.η * (A.CU + 2 * A.CH) ≤ 1 / 2
  η_small3 : A.Γ.η ≤ Real.pi * A.P.ts / 16
end Data
end TruthMines.Results.TwistPatterns.Reflection
