module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Near pairs and long averages in Montgomery's conjecture

All pairs are ordered. Repeated ordinates are distinct indices. The
statistic uses Montgomery's weight and the main term T log T / (2π).
The number-theoretic inputs are hypotheses, given separately below.
-/

@[expose] public section

noncomputable section

open Real Set Filter Finset MeasureTheory

namespace TruthMines.MontgomeryPairs

def mainTerm (T : ℝ) : ℝ := T * log T / (2*π)

def scale (X : ℝ) : ℝ := log (X / (2*π))

structure Spectrum where
  γ : ℕ → ℝ
  n : ℝ → ℕ
  mono : Monotone γ
  count : ∀ i T, i < n T ↔ γ i ≤ T
  asymptotic : Tendsto (fun T => (n T : ℝ) / mainTerm T) atTop (nhds 1)

namespace Spectrum

variable (z : Spectrum)

def freq (T : ℝ) (i j : ℕ) : ℝ := log T * (z.γ i - z.γ j)

def weight (i j : ℕ) : ℝ := 4 / (4 + (z.γ i - z.γ j)^2)

def statistic (T α : ℝ) : ℝ :=
  (∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), z.weight i j * cos (α * z.freq T i j)) / mainTerm T

def average (T b L : ℝ) : ℝ := (∫ α in b..b+L, z.statistic T α) / L

def closePairs (T δ : ℝ) : ℝ :=
  ∑ i ∈ range (z.n T), (((range (z.n T)).filter
    (fun j => j ≠ i ∧ |z.freq T i j| ≤ δ)).card : ℝ)

end Spectrum

/-- A single window in height. The real function f is the imaginary part
of the product of zeta and a mollifier on the line. Its normalized
derivative gives the real part of the detector D at the ordinates.
Q denotes Xu's shifted prime sum J+a. -/
structure Data where
  w : ℕ → ℝ
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  D : ℕ → ℂ
  Q : ℕ → ℂ

def sample (z : Spectrum) (X : ℝ) (d : Data) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (z.n (2*X)), d.w i * u i

def left : ℝ := 1.00005
def right : ℝ := 1.99995

/-- One-sided bounds with slack for the first and second moments.
The normalization is the sum of the weights. See the accompanying
derivation from Xu, Lemmas 2.3 and 4.3 and Corollary 4.4. -/
def Moments (z : Spectrum) (X : ℝ) (d : Data) : Prop :=
  let E := sample z X d
  let m := E (fun _ => 1)
  m ≤ 1.00001 * mainTerm X ∧
  0.429163 * m ≤ E (fun i => (d.D i).re) ∧
  0.335710 * m ≤ E (fun i => (d.Q i).re) ∧
  E (fun i => Complex.normSq (d.D i)) ≤ 0.266630 * m ∧
  E (fun i => (d.D i).re * (d.Q i).re + (d.D i).im * (d.Q i).im) ≤ 0.195800 * m ∧
  E (fun i => Complex.normSq (d.Q i)) ≤ 0.169372 * m

/-- The window hypotheses consist of a cutoff, elementary derivative
data, a continuous mean-square bound, the upper side of the explicit
formula with a nonnegative kernel, and five discrete moments. -/
structure Window (z : Spectrum) (K : ℝ → ℝ) (C X : ℝ) (d : Data) : Prop where
  nonneg : ∀ i, 0 ≤ d.w i
  bounded : ∀ i, d.w i ≤ 1
  support : ∀ i, 0 < d.w i → z.γ i ∈ Icc (1.00001*X) (1.99999*X)
  plateau : ∀ i, z.γ i ∈ Icc (left*X) (right*X) → d.w i = 1
  deriv : ∀ t, HasDerivAt d.f (d.f' t) t
  deriv' : ∀ t, HasDerivAt d.f' (d.f'' t) t
  continuous : Continuous d.f''
  zero : ∀ i, d.f (z.γ i) = 0
  repeated : ∀ i, z.γ i = z.γ (i+1) → d.f' (z.γ i) = 0
  detector : ∀ i, d.f' (z.γ i) = scale X * (d.D i).re
  energy : (∫ t in X..2*X, (d.f'' t)^2) ≤ C * mainTerm X * scale X ^ 3
  formula : ∀ i, 0 < d.w i →
    ∑ j ∈ range (z.n (2*X)), K (scale X * (z.γ i - z.γ j)) ≤ 2 - 2 * (d.Q i).re + 0.000001
  moments : Moments z X d

/-- The common kernel and the energy constant are independent of height. -/
def WindowInput (z : Spectrum) : Prop :=
  ∃ (K : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContinuousAt K 0 ∧ K 0 = 1 ∧ (∀ t, 0 ≤ K t) ∧
    ∀ᶠ X in atTop, ∃ d, Window z K C X d

end TruthMines.MontgomeryPairs
