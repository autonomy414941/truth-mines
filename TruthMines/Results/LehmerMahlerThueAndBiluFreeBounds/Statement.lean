module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Sqrt
public import TruthMines.Results.LehmerMahlerCongruenceBounds.Statement

/-!
# Statements for Thue-Pigeonhole and Bilu-Free Mahler Measure Bounds

Defines centered residue distances (`centeredResidue`, `singleClassCenteredShift`,
`singleClassDelta`), the Bilu-free single-class constant `biluFreeSingleClassConstant` and
`jhaThangaduraiEtaEnvelope`, and the 3D-pigeonhole two-class parameters (`twoClassPigeonholeStep`,
`twoClassOddDelta`, `twoClassMaxDelta`), together with the four settled pure-kernel claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds

open scoped Polynomial
open Polynomial
open TruthMines.Results.LehmerMahlerCongruenceBounds

/-- Centered residue of `x` modulo `m` lying in `(-m/2, m/2]` (when `m ≥ 1`). -/
def centeredResidue (m : ℕ) (x : ℤ) : ℤ :=
  let rem := x % (m : ℤ)
  if 2 * rem ≤ (m : ℤ) then rem else rem - (m : ℤ)

/-- Centered shift `c ≡ r - 1 (mod m)` satisfying `2 |c| ≤ m`. -/
def singleClassCenteredShift (m : ℕ) (r : ℤ) : ℤ :=
  centeredResidue m (r - 1)

/-- Distance `δ(m, r) = min_{t ∈ ℤ} |r - 1 + t m|` from `r` to `1` modulo `m`. -/
def singleClassDelta (m : ℕ) (r : ℤ) : ℕ :=
  (singleClassCenteredShift m r).natAbs

/-- Closed-form Bilu-free lower-bound constant for single-class families `𝒫_{m, r}`. -/
noncomputable def biluFreeSingleClassConstant (m : ℕ) (r : ℤ) : ℝ :=
  let δ := singleClassDelta m r
  if δ = 0 then
    (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5)
  else if (m : ℤ) ∣ r then
    Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
  else if δ = 1 then
    if m = 3 then ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) else (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5)
  else if 2 * δ = m then
    (Real.sqrt ((δ : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5)
  else if m = 2 * δ + 1 then
    if δ = 2 then (2 : ℝ) ^ ((2 : ℝ) / 5) else ((m : ℝ) / 6) ^ ((4 : ℝ) / 5)
  else if m = 2 * δ + 2 then
    if singleClassCenteredShift m r = (δ : ℤ) then
      Real.sqrt (((δ : ℝ) + 1) ^ 2 + 1) / 2
    else if δ = 2 then
      (2 : ℝ) ^ ((2 : ℝ) / 5)
    else
      (((δ : ℝ) + 2) / 4) ^ ((4 : ℝ) / 5)
  else
    let base := min ((17 : ℝ) / 10) (((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ ((4 : ℝ) / 5))
    if 17 ≤ m ∧ 3 ≤ δ then
      max base
        (min (max (2 : ℝ) ((δ : ℝ) - 2))
          (((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5)))
    else
      base

/-- Two-term upper envelope `min(log(3/2), log(m/(2δ))/40)` for Jha–Thangadurai Corollary 1.1. -/
noncomputable def jhaThangaduraiEtaEnvelope (m δ : ℕ) : ℝ :=
  min (Real.log ((3 : ℝ) / 2)) (Real.log ((m : ℝ) / (2 * (δ : ℝ))) / 40)

/-- Existence witness for the integer cube-root floor `⌊m^(2 / 3)⌋`. -/
lemma exists_sq_lt_succ_cube (m : ℕ) : ∃ K : ℕ, m * m < (K + 1) ^ 3 :=
  ⟨m, by nlinarith⟩

/-- Pure-`ℕ` integer floor `⌊m^(2 / 3)⌋`, defined as the least `K : ℕ` with `m^2 < (K + 1)^3`. -/
def twoClassPigeonholeStep (m : ℕ) : ℕ :=
  Nat.find (exists_sq_lt_succ_cube m)

/-- Distance `δ_a(m, a) = min_{t ∈ ℤ} |a + t m|` of the odd-index residue `a` from `0` modulo `m`. -/
def twoClassOddDelta (m : ℕ) (a : ℤ) : ℕ :=
  (centeredResidue m a).natAbs

/-- Maximum distance `max(min_t |a + t m|, min_t |b - 1 + t m|)` governing two-class nonvanishing. -/
def twoClassMaxDelta (m : ℕ) (a b : ℤ) : ℕ :=
  max (twoClassOddDelta m a) (singleClassDelta m b)

/-- Thue 2D-pigeonhole unbounded `δ(m, r)`-growth theorem breaking the `3 / 2` ceiling of
Jha–Thangadurai `Corollary 1.1` (`2 δ(m, r) < m`). -/
def Claim.thueSingleClassUnboundedDeltaGrowthTheorem : Prop :=
  (∀ (m : ℕ) (r : ℤ) (P : ℤ[X]),
    17 ≤ m → Nat.sqrt m < singleClassDelta m r → InSingleResidueClass (m : ℤ) r P →
      ((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P ∧
        (Real.sqrt (m : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (m : ℕ) (r : ℤ) (P : ℤ[X]),
    17 ≤ m → 3 ≤ singleClassDelta m r → InSingleResidueClass (m : ℤ) r P →
      min (max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2))
        ((Real.sqrt (2 * (singleClassDelta m r : ℝ)) / 4) ^ ((4 : ℝ) / 5)) ≤
          intMahlerMeasure P)

/-- Cap-free odd-modulus boundary doubled-lift power law `((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and
`((2δ + 1) / 6)^(4 / 5) ≤ M(P)` across all `δ ≥ 3`. -/
def Claim.oddBoundaryDoubledPowerLawTheorem : Prop :=
  ∀ (δ : ℕ) (P : ℤ[X]), 3 ≤ δ →
    (InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 1) P ∨
      InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 2) P) →
      (((2 * (δ : ℝ) + 1) / 6) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1)) ∧
        (((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P)

/-- Non-reciprocal triple-lift sharpening at `(m, r) = (3, 2)`, closed-form elementary resultant
constants `biluFreeSingleClassConstant m r > 1` across all `m ≥ 2` and `r ∈ ℤ`, and strict
domination over `exp(jhaThangaduraiEtaEnvelope m δ)`. -/
def Claim.completeBiluFreeSingleClassAndMod3RecordTheorem : Prop :=
  (∀ P : ℤ[X], InSingleResidueClass 3 2 P →
    ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (m : ℕ) (r : ℤ), 2 ≤ m →
    1 < biluFreeSingleClassConstant m r ∧
      (∀ P : ℤ[X], InSingleResidueClass (m : ℤ) r P →
        biluFreeSingleClassConstant m r ≤ intMahlerMeasure P)) ∧
  (∀ (m : ℕ) (r : ℤ), 2 ≤ singleClassDelta m r → 2 * singleClassDelta m r < m →
    Real.exp (jhaThangaduraiEtaEnvelope m (singleClassDelta m r)) <
      biluFreeSingleClassConstant m r)

/-- Explicit Bilu-free 3D-pigeonhole Mahler measure lower bound and unbounded power-law growth
across all high-residue two-class alternating families `𝒫_{m, a, b}` (`m ≥ 217`). -/
def Claim.threeDimensionalPigeonholeTwoClassPowerLawTheorem : Prop :=
  (∀ (m : ℕ) (a b : ℤ), 217 ≤ m → twoClassPigeonholeStep m < twoClassMaxDelta m a b →
    let c := min (max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1))
      (((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3))
    1 < c ∧ (∀ P : ℤ[X], InAlternatingResidueClass (m : ℤ) a b P → c ≤ intMahlerMeasure P)) ∧
  (∀ (m : ℕ) (a b : ℤ) (P : ℤ[X]),
    217 ≤ m → twoClassPigeonholeStep m < twoClassOddDelta m a →
      InAlternatingResidueClass (m : ℤ) a b P →
        ((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P ∧
          (((m : ℝ) ^ ((1 : ℝ) / 3)) / 6) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P)

end TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds
