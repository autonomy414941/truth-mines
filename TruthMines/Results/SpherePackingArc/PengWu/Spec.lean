/-
SPDX-License-Identifier: CC-BY-4.0
Adapted from Spec.lean by Qian Peng and Peiwei Wu (2026),
Sphere packing and a strict asymptotic bound for the Hermite constant, v1.2.0.
Source https://doi.org/10.5281/zenodo.25408059
License https://creativecommons.org/licenses/by/4.0/
Module paths, namespace and documentation changed. See NOTICE.md in this directory.
Kept only the definitions used for the unrestricted packing rate.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Euclidean packing density and the positive-measure crossing identity
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace FourierTransform

namespace SpherePackingPW

/-- Ambient `n`-dimensional Euclidean space. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Half-period constant `T = π / 2`. -/
def T : ℝ := Real.pi / 2

/-- Critical gap constant `p = 1 / T = 2 / π`. -/
def pCrit : ℝ := 2 / Real.pi

/-- Volume `V_n` of the unit Euclidean ball in `ℝ^n`. -/
def unitBallVol (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : Euc n) 1)

/-- A full-rank lattice in `ℝ^n` is a discrete `ℤ`-submodule spanning `ℝ^n` over `ℝ`. -/
def IsFullRankLattice {n : ℕ} (L : Submodule ℤ (Euc n)) : Prop :=
  ∃ (_ : DiscreteTopology L), IsZLattice ℝ L

/-- Dual lattice `L* = {w ∈ ℝ^n : ∀ v ∈ L, ⟪w, v⟫ ∈ ℤ}`. -/
def dualLattice {n : ℕ} (L : Submodule ℤ (Euc n)) : Submodule ℤ (Euc n) where
  carrier := {w : Euc n | ∀ v ∈ L, ∃ k : ℤ, ⟪w, v⟫ = (k : ℝ)}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb v hv
    rcases ha v hv with ⟨ka, hka⟩
    rcases hb v hv with ⟨kb, hkb⟩
    refine ⟨ka + kb, ?_⟩
    rw [inner_add_left, hka, hkb, Int.cast_add]
  smul_mem' := by
    intro c x hx v hv
    rcases hx v hv with ⟨k, hk⟩
    refine ⟨c * k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c x, real_inner_smul_left, hk, Int.cast_mul]

/-- Covolume `d = covol(L)` (volume of a fundamental cell, not the Gram determinant `d^2`). -/
def covol {n : ℕ} (L : Submodule ℤ (Euc n)) : ℝ :=
  ZLattice.covolume L volume

/-- A set of ball centers `X ⊂ ℝ^n` with minimum pairwise distance at least `r > 0`
(equivalently, pairwise disjoint open balls of radius `r / 2`). -/
def IsPacking {n : ℕ} (r : ℝ) (X : Set (Euc n)) : Prop :=
  0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x - y‖

/-- Upper density of a packing of open balls of radius `r / 2` centered at `X` in `ℝ^n`. -/
def packingUpperDensity {n : ℕ} (r : ℝ) (X : Set (Euc n)) : ℝ :=
  limsup (fun R : ℝ =>
    volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
      volume.real (Metric.ball (0 : Euc n) R)) atTop

/-- Supremum `Δ_n` of upper densities of packings of congruent balls in `ℝ^n`. -/
def DeltaPacking (n : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}

/-- Real Laplace transform `L_μ(m, t) = ∫ exp(-m t x) dμ(x)`. -/
def laplaceReal (m : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(m * t * x)) ∂μ

/-- Complex Laplace transform `L_μ(m, z) = ∫ exp(-m z x) dμ(x)`. -/
def laplaceComplex (m : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(m : ℂ) * z * (x : ℂ)) ∂μ

/-- A positive-measure crossing pair `(μ, ν)` at dimension parameter `m > 0` and primal gap `q > 0`
(Section 1, eqs. (2)–(3)). -/
structure CrossingPair (m q : ℝ) where
  μ : Measure ℝ
  ν : Measure ℝ
  hm : 0 < m
  hq : 0 < q
  hμ_ne : μ ≠ 0
  hμ_supp : μ (Set.Iio q) = 0
  hν_supp : ν (Set.Iio 0) = 0
  hμ_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ
  hν_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) ν
  hcross : ∀ t : ℝ, 0 < t →
    laplaceReal m ν t = t ^ (-m) * (1 + laplaceReal m μ (1 / t))

/-- A crossing pair normalized by `sup_{t > 0} t^m f(t) = 1` (Section 2, eq. (6)). -/
structure NormalizedCrossingPair (m q : ℝ) extends CrossingPair m q where
  hnorm : (⨆ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ m * laplaceReal m μ t) = 1

end SpherePackingPW
