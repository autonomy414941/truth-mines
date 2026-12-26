-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Sol, Strip, Identity, SolLambda, Main.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.MapData

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

def qE (c : ℝ) : ℝ := Real.conjExponent (2 / c)

def K2 : ℝ := ∫ t : ℝ, (2 + |t|) ^ (-2 : ℝ)

def Kq (c : ℝ) : ℝ := ∫ u : ℝ, (1 + |u|) ^ (-qE c)

def Cb (c d : ℝ) : ℝ := 2 / (Real.pi * d) * (2 * K2 + 2 * Kq c)

def Cth (θ : ℝ) : ℝ := Cb θ (θ / 2) + Cb (θ / 4) (θ / 4)

namespace GammaData
variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

def Cint (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (Γ.f D i (pt c t) / (z - pt c t) - Γ.f D (X.bar i) (pt c t) / (z + pt c t))

def Cc (D : ι → ℂ → ℂ) (c : ℝ) (i : ι) (z : ℂ) : ℂ := ∫ t, Γ.Cint D c i z t

end GammaData

structure Sol {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X) where
  D : ι → ℂ → ℂ
  lo : ℝ
  lo_lt_θ : lo < -P.θ
  D_diff : ∀ i, DifferentiableOn ℂ (D i) {z | lo < z.re}
  D_le : ∀ i {z : ℂ}, lo ≤ z.re → ‖D i z‖ ≤ P.r * Γ.ℓ i z.im
  D'_le : ∀ i {z : ℂ}, -P.θ ≤ z.re → ‖deriv (D i) z‖ ≤ P.r * Γ.ℓ i z.im
  D_conj : ∀ i {z : ℂ}, lo ≤ z.re → D (X.bar i) (conj z) = conj (D i z)
  ℓ_big : ∀ i t, 8 * Real.log 2 / P.θ ≤ Γ.ℓ i t

end TruthMines.Results.TwistPatterns.Reflection
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι]

structure Fix (A : Data ι) where
  Dp : ι → ℝ → ℂ
  Dm : ι → ℝ → ℂ
  ball : A.Γ.Ball Dp Dm
  eq_p : ∀ i t, A.T Dp Dm i (pt A.P.θ t) = Dp i t
  eq_m : ∀ i t, A.T Dp Dm i (pt (-A.P.θ) t) = Dm i t

namespace Fix
variable {A : Data ι} (F : A.Fix) (hS : A.Small)

def D : ι → ℂ → ℂ := A.T F.Dp F.Dm

end Fix
end Data
end TruthMines.Results.TwistPatterns.Reflection
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data
variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def logLocal (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  (A.S.s p (k + 1) (T p) : ℂ) * A.X.val i p ^ (k + 1) * (p : ℂ) ^ (-(((k : ℂ) + 1) * s)) /
    ((k : ℂ) + 1)

def LogF (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) : ℂ := ∑' p, ∑' k, A.logLocal T i s p k

end Data
end TruthMines.Results.TwistPatterns.Reflection
open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Sol
variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

def Xi (i : ι) (z : ℂ) : ℂ :=
  (Γ.B F.D i z + Γ.ω i * Γ.B F.D (X.bar i) (-z)) * cexp (Γ.Cc F.D P.θ i z)

def E1 (i : ι) (z : ℂ) : ℂ := Γ.B F.D i z * cexp (Γ.Cc F.D (P.θ / 4) i z)

open Classical in
def Lz (i : ι) (z : ℂ) : ℂ :=
  if P.θ / 2 ≤ z.re then F.E1 i z
  else if z.re ≤ -(P.θ / 2) then Γ.ω i * F.E1 (X.bar i) (-z)
  else F.Xi i z

def Lam (i : ι) (s : ℂ) : ℂ := F.Lz i (s - 1 / 2)

end Sol
end TruthMines.Results.TwistPatterns.Reflection
open Complex
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

def Lfac {P : Params} (S : Local P) (p : Nat.Primes) (t : ℝ) (x : ℂ) : ℂ :=
  cexp (∑' k : ℕ, (S.s p (k + 1) t : ℂ) * x ^ (k + 1) / ((k : ℂ) + 1))

end TruthMines.Results.TwistPatterns.Reflection
