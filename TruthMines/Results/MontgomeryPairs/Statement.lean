module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Analytic.Order

/-!
# Statements for Montgomery Pair-Correlation Long Averages

Declares the spectrum, window input, Xu's mollifier/prime-sum parameters and
analytic hypotheses, and the two claims `Claim.long_averages` and
`Claim.zeta_long_averages`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Finset MeasureTheory

namespace TruthMines.Results.MontgomeryPairs

def mainTerm (T : ℝ) : ℝ := T * log T / (2 * π)

def scale (X : ℝ) : ℝ := log (X / (2 * π))

structure Spectrum where
  γ : ℕ → ℝ
  n : ℝ → ℕ
  mono : Monotone γ
  count : ∀ i T, i < n T ↔ γ i ≤ T
  asymptotic : Tendsto (fun T => (n T : ℝ) / mainTerm T) atTop (nhds 1)

namespace Spectrum

variable (z : Spectrum)

def freq (T : ℝ) (i j : ℕ) : ℝ := log T * (z.γ i - z.γ j)

def weight (i j : ℕ) : ℝ := 4 / (4 + (z.γ i - z.γ j) ^ 2)

def statistic (T α : ℝ) : ℝ :=
  (∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), z.weight i j * cos (α * z.freq T i j)) / mainTerm T

def average (T b L : ℝ) : ℝ := (∫ α in b..b + L, z.statistic T α) / L

def closePairs (T δ : ℝ) : ℝ :=
  ∑ i ∈ range (z.n T), (((range (z.n T)).filter
    (fun j => j ≠ i ∧ |z.freq T i j| ≤ δ)).card : ℝ)

end Spectrum

structure Data where
  w : ℕ → ℝ
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  D : ℕ → ℂ
  Q : ℕ → ℂ

def sample (z : Spectrum) (X : ℝ) (d : Data) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (z.n (2 * X)), d.w i * u i

def left : ℝ := 1.00005
def right : ℝ := 1.99995

def Moments (z : Spectrum) (X : ℝ) (d : Data) : Prop :=
  let E := sample z X d
  let m := E (fun _ => 1)
  m ≤ 1.00001 * mainTerm X ∧
  0.429163 * m ≤ E (fun i => (d.D i).re) ∧
  0.335710 * m ≤ E (fun i => (d.Q i).re) ∧
  E (fun i => Complex.normSq (d.D i)) ≤ 0.266630 * m ∧
  E (fun i => (d.D i).re * (d.Q i).re + (d.D i).im * (d.Q i).im) ≤ 0.195800 * m ∧
  E (fun i => Complex.normSq (d.Q i)) ≤ 0.169372 * m

structure Window (z : Spectrum) (K : ℝ → ℝ) (C X : ℝ) (d : Data) : Prop where
  nonneg : ∀ i, 0 ≤ d.w i
  bounded : ∀ i, d.w i ≤ 1
  support : ∀ i, 0 < d.w i → z.γ i ∈ Icc (1.00001 * X) (1.99999 * X)
  plateau : ∀ i, z.γ i ∈ Icc (left * X) (right * X) → d.w i = 1
  deriv : ∀ t, HasDerivAt d.f (d.f' t) t
  deriv' : ∀ t, HasDerivAt d.f' (d.f'' t) t
  continuous : Continuous d.f''
  zero : ∀ i, d.f (z.γ i) = 0
  repeated : ∀ i, z.γ i = z.γ (i + 1) → d.f' (z.γ i) = 0
  detector : ∀ i, d.f' (z.γ i) = scale X * (d.D i).re
  energy : (∫ t in X..2 * X, (d.f'' t) ^ 2) ≤ C * mainTerm X * scale X ^ 3
  formula : ∀ i, 0 < d.w i →
    ∑ j ∈ range (z.n (2 * X)), K (scale X * (z.γ i - z.γ j)) ≤ 2 - 2 * (d.Q i).re + 0.000001
  moments : Moments z X d

def WindowInput (z : Spectrum) : Prop :=
  ∃ (K : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContinuousAt K 0 ∧ K 0 = 1 ∧ (∀ t, 0 ≤ K t) ∧
    ∀ᶠ X in atTop, ∃ d, Window z K C X d

namespace Xu

def θ : ℝ := 49999 / 100000
def ψ : ℝ := 99999 / 100000

def P (x : ℝ) : ℝ := 1.07 * x - 0.56 * x ^ 2

def taper (u : ℝ) : ℝ := P (1 - u / θ)

def g (v : ℝ) : ℝ := 21 / 20 - 3 / 5 * v ^ 2

def test (x : ℝ) : ℝ := (∫ v in -(1 / 2)..1 / 2, g v * cos (ψ * x * v)) ^ 2

def k (u : ℝ) : ℝ :=
  (∫ v in u / ψ - 1 / 2..1 / 2, g v * g (v - u / ψ)) / ψ

def offset : ℝ := 1 - k 0 / 2

def A : ℝ := P 1 / 2 + ∫ u in 0..θ, taper u

def V : ℝ := ((P 1) ^ 2 + (∫ u in (0 : ℝ)..1, (deriv P u) ^ 2) / θ) / 12

def μ : ℝ := -(∫ u in 0..ψ, u * k u)

def meanQ : ℝ := μ + offset

def secondD : ℝ := A ^ 2 + V

def secondQ : ℝ := meanQ ^ 2 + (∫ u in 0..ψ, u * (k u) ^ 2) - μ ^ 2

def mixed : ℝ :=
  A * meanQ +
    (∫ u in 0..θ, k u * ((P 1 - taper u) / 2 + (∫ v in 0..u, taper v) - P 1 * (u + u ^ 2) / 2)) +
    (∫ u in θ..ψ, k u * (A - P 1 * (u + u ^ 2) / 2))

def ρ (t : ℝ) : ℂ := 1 / 2 + t * Complex.I

def labels (z : Spectrum) (t : ℝ) : Finset ℕ :=
  (range (z.n t)).filter fun i => z.γ i = t

def CriticalZeros (z : Spectrum) : Prop :=
  (∀ i, 0 < z.γ i) ∧ ∀ t > 0, analyticOrderAt riemannZeta (ρ t) = (labels z t).card

def terms (X a : ℝ) : Finset ℕ := Finset.Icc 1 ⌊exp (a * scale X)⌋₊

def B (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ terms X θ, (ArithmeticFunction.moebius n : ℂ) * (taper (log n / scale X) : ℂ) *
    Complex.exp (-s * (log n : ℝ))

def J (X : ℝ) (s : ℂ) : ℂ :=
  (∑ n ∈ terms X ψ, (ArithmeticFunction.vonMangoldt n : ℂ) * (k (log n / scale X) : ℂ) *
    Complex.exp (-s * (log n : ℝ))) / (scale X : ℂ)

def product (X : ℝ) (s : ℂ) : ℂ := riemannZeta s * B X s

def D (X t : ℝ) : ℂ := deriv riemannZeta (ρ t) * B X (ρ t) / (scale X : ℂ)

def Q (X t : ℝ) : ℂ := J X (ρ t) + offset

def data (z : Spectrum) (W : ℝ → ℝ) (X : ℝ) : Data where
  w i := W (z.γ i / X)
  f t := (-Complex.I * product X (ρ t)).re
  f' t := (deriv (product X) (ρ t)).re
  f'' t := -(deriv (deriv (product X)) (ρ t)).im
  D i := D X (z.γ i)
  Q i := Q X (z.γ i)

structure Cutoff (W : ℝ → ℝ) : Prop where
  range : ∀ u, W u ∈ Set.Icc 0 1
  support : ∀ u, 0 < W u → u ∈ Set.Icc 1.00001 1.99999
  plateau : ∀ u ∈ Set.Icc left right, W u = 1

def mass (z : Spectrum) (W : ℝ → ℝ) (X : ℝ) := sample z X (data z W X) (fun _ => 1)

def expectation (z : Spectrum) (W : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ) : ℝ :=
  sample z X (data z W X) (fun i => G X (z.γ i)) / mass z W X

def DiscreteMoments (z : Spectrum) (W : ℝ → ℝ) : Prop :=
  let E := expectation z W
  Tendsto (E (fun X t => (D X t).re)) atTop (nhds A) ∧
  Tendsto (E (fun X t => (Q X t).re)) atTop (nhds meanQ) ∧
  Tendsto (E (fun X t => Complex.normSq (D X t))) atTop (nhds secondD) ∧
  Tendsto (E (fun X t => (D X t * star (Q X t)).re)) atTop (nhds mixed) ∧
  Tendsto (E (fun X t => Complex.normSq (Q X t))) atTop (nhds secondQ)

def ExplicitFormula (z : Spectrum) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∀ i, z.γ i ∈ Set.Icc X (2 * X) →
    ∑ j ∈ range (z.n (2 * X)), test (scale X * (z.γ i - z.γ j)) ≤
      k 0 * scale (z.γ i) / scale X - 2 * (J X (ρ (z.γ i))).re + ε

def ContinuousMoment : Prop :=
  ∃ C > 0, ∀ᶠ X in atTop,
    (∫ t in X..2 * X, Complex.normSq (deriv (deriv (product X)) (ρ t))) ≤
      C * mainTerm X * scale X ^ 3

end Xu

/-- Long averages for every ordered spectrum satisfying the analytic window inputs. -/
def Claim.long_averages : Prop :=
  ∀ {z : Spectrum}, WindowInput z →
    (∀ᶠ L in atTop, ∀ᶠ T in atTop, ∀ b, z.average T b L < 1.293) ∧
    (∀ b ≥ 0, ∀ᶠ L in atTop, ∀ᶠ T in atTop, 0.936 < z.average T b L)

/-- The two bounds for the positive critical zeros with their true multiplicities,
conditional on the counting asymptotic in `Spectrum` and the three analytic inputs. -/
def Claim.zeta_long_averages : Prop :=
  ∀ {z : Spectrum} {W : ℝ → ℝ},
    Xu.CriticalZeros z → Xu.Cutoff W → Xu.DiscreteMoments z W →
    Xu.ExplicitFormula z → Xu.ContinuousMoment →
    (∀ᶠ L in atTop, ∀ᶠ T in atTop, ∀ b, z.average T b L < 1.293) ∧
    (∀ b ≥ 0, ∀ᶠ L in atTop, ∀ᶠ T in atTop, 0.936 < z.average T b L)

end TruthMines.Results.MontgomeryPairs
