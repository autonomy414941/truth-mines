module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement: A near inverse-square Mahler gap for sparse rational presentations

States `Claim.angular_gap` and `Claim.sparse_presentation`: for integer
polynomials with `M(P) > 1` and `M(Q) = 1`, any presentation `P * B = Q * A`
yields a quantitative Mahler gap of order `s⁻² (1 + log s)⁻⁶` in the combined
support size `s = #A.support + #B.support`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter
open Core.NumberTheory.MahlerMeasure.LogKernel (phase)

def mass (s : Finset ℕ) (u : ℕ → ℝ) : ℝ := ∑ i ∈ s, u i ^ 2

def sample (U : Series) (n : ℕ) := ‖coeff n U / (n : ℂ)‖

/-- The positive angular Fourier modes, before division by the frequency. -/
def angles (p : Polynomial ℂ) : Series := (p.roots.map (fun x => moment (phase x))).sum

/-- The gap parameter depends only on the combined term count of a rational
presentation. -/
def budget (s : ℕ) : ℕ := 2000 + 32 * (s + 2)

def gapSize (s : ℕ) : ℝ :=
  1 / (80000 * (budget s : ℝ) ^ 2 * (8 * (1 + Real.log (budget s))) ^ 6)

/-- Quantitative Mahler gap under an angular square-sum bound. -/
def Claim.angular_gap : Prop :=
  ∀ {P Q : Polynomial ℤ} {k : ℕ},
    1 < (overC P).mahlerMeasure → (overC Q).mahlerMeasure = 1 →
    2000 ≤ k →
    (∀ N, 32 * mass (Icc 1 N) (sample (angles (overC P) - angles (overC Q))) ≤ (k : ℝ) ^ 2) →
    1 < 80000 * ((overC P).mahlerMeasure - 1) * (k : ℝ) ^ 2 * (8 * (1 + Real.log k)) ^ 6

/-- **Sparse rational presentation theorem.** For integer polynomials of
measure `M(P) > 1` and `M(Q) = 1`, any presentation of `P / Q` as `A / B`
gives a gap of order `s⁻² (1 + log s)⁻⁶` in the total term count `s` of
`A` and `B`. -/
def Claim.sparse_presentation : Prop :=
  ∀ {A B : Polynomial ℂ} {P Q : Polynomial ℤ},
    1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
    (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 → B ≠ 0 →
    P.map (Int.castRingHom ℂ) * B = Q.map (Int.castRingHom ℂ) * A →
    1 + gapSize (#A.support + #B.support) < (P.map (Int.castRingHom ℂ)).mahlerMeasure

end TruthMines.Results.AngularLehmer
