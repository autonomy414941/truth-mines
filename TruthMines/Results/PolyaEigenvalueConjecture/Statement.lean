module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Statements for Pólya's Eigenvalue Conjecture and Convex Neumann Bounds

Self-contained definitions and headline claims for
`TruthMines.Results.PolyaEigenvalueConjecture`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

@[expose] public section

namespace TruthMines.Results.PolyaEigenvalueConjecture

noncomputable section

/-- Volume `ω_d = π^{d/2} / Γ(d/2 + 1)` of the unit ball in `ℝ^d`. -/
def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Classical Weyl phase-space constant `C_W(d) = ω_d / (2π)^d`. -/
def weylConstant (d : ℕ) : ℝ :=
  unitBallVolume d / (2 * Real.pi) ^ d

/-- Kröger's universal Riesz-1 / counting factor `2 / (d + 2)`. -/
def krogerFactor (d : ℕ) : ℝ :=
  2 / ((d : ℝ) + 2)

/-- Apéry's constant `ζ(3) = ∑' n : ℕ, 1 / (n + 1)^3`. -/
def aperyZetaThree : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3

/-- Exact asymptotic Riesz-mean saving constant from the Nearest-Neighbor Forest Ladder:
`Σ_* = 2 ζ(3) - π² / 3 + 1`. -/
def forestLadderConstant : ℝ :=
  2 * aperyZetaThree - Real.pi ^ 2 / 3 + 1

/-- Exact normalized multi-scale convex Neumann counting multiplier. -/
def forestNeumannCountingFactor (d : ℕ) (j_d : ℝ) : ℝ :=
  (1 / (1 - forestLadderConstant * (Real.pi / (4 * j_d)) ^ 2)) * krogerFactor d

/-- A finite point set `P : Finset E` is `ρ`-separated if `ρ ≤ ‖x - y‖` for all `x ≠ y` in `P`. -/
def IsSeparated {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) (P : Finset E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ ‖x - y‖

/-- A finite subset `P ⊆ Ω` is maximal `ρ`-separated in `Ω`. -/
def IsMaximalSeparated {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (Ω : Set E) (P : Finset E) : Prop :=
  (P : Set E) ⊆ Ω ∧ IsSeparated ρ P ∧ ∀ y ∈ Ω, ∃ p ∈ P, ‖y - p‖ < ρ

/-- A discrete monotone unbounded non-negative Laplacian eigenvalue sequence on a `d`-dimensional
domain (`d ≥ 1`) of volume `vol > 0`, indexed with multiplicity from `0`. -/
structure DiscreteSpectrum where
  dim : ℕ
  one_le_dim : 1 ≤ dim
  vol : ℝ
  vol_pos : 0 < vol
  eig : ℕ → ℝ
  eig_nonneg : ∀ k : ℕ, 0 ≤ eig k
  eig_mono : Monotone eig
  eig_tendsto : Tendsto eig atTop atTop

lemma finite_sublevel (S : DiscreteSpectrum) (lam : ℝ) :
    ({k : ℕ | S.eig k ≤ lam} : Set ℕ).Finite := by
  obtain ⟨B, hB⟩ := (tendsto_atTop.mp S.eig_tendsto (lam + 1)).exists_forall_of_atTop
  refine (Set.finite_Iio B).subset (fun k hk => ?_)
  change S.eig k ≤ lam at hk
  by_contra hge
  have hlt : lam + 1 ≤ S.eig k := hB k (not_lt.mp hge)
  linarith

lemma finite_strictSublevel (S : DiscreteSpectrum) (lam : ℝ) :
    ({k : ℕ | S.eig k < lam} : Set ℕ).Finite :=
  (finite_sublevel S lam).subset (fun _ (hk : S.eig _ < lam) => le_of_lt hk)

/-- Finite index set `{k : ℕ | S.eig k ≤ lam}`. -/
def sublevelFinset (S : DiscreteSpectrum) (lam : ℝ) : Finset ℕ :=
  (finite_sublevel S lam).toFinset

/-- Finite index set `{k : ℕ | S.eig k < lam}`. -/
def strictSublevelFinset (S : DiscreteSpectrum) (lam : ℝ) : Finset ℕ :=
  (finite_strictSublevel S lam).toFinset

/-- Inclusive eigenvalue counting function `N(λ) = #{k : S.eig k ≤ λ}`. -/
def countingFn (S : DiscreteSpectrum) (lam : ℝ) : ℕ :=
  (sublevelFinset S lam).card

/-- Strict eigenvalue counting function `N⁻(λ) = #{k : S.eig k < λ}`. -/
def strictCountingFn (S : DiscreteSpectrum) (lam : ℝ) : ℕ :=
  (strictSublevelFinset S lam).card

/-- Riesz mean of order `γ ≥ 0`: `R_γ(λ) = ∑_{S.eig k ≤ λ} (λ - S.eig k)^γ`. -/
def rieszMean (S : DiscreteSpectrum) (γ lam : ℝ) : ℝ :=
  ∑ k ∈ sublevelFinset S lam, (lam - S.eig k) ^ γ

/-- `α`-scaled Neumann Pólya strict-counting lower bound. -/
def SatisfiesNeumannPolyaScaled (S : DiscreteSpectrum) (α : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    α * weylConstant S.dim * S.vol * lam ^ ((S.dim : ℝ) / 2) ≤ (strictCountingFn S lam : ℝ)

/-- Axiomatic package of a bounded convex Neumann domain `Ω ⊂ ℝ^d` (`d ≥ 2`). -/
structure ConvexNeumannDomain (d : ℕ) where
  two_le_dim : 2 ≤ d
  domain : Set (EuclideanSpace ℝ (Fin d))
  domain_nonempty : domain.Nonempty
  domain_bounded : Bornology.IsBounded domain
  domain_convex : Convex ℝ domain
  spec : DiscreteSpectrum
  spec_dim : spec.dim = d
  eig_zero : spec.eig 0 = 0
  eig_one_pos : 0 < spec.eig 1
  besselZero : ℝ
  besselZero_ge_cube : Real.pi * √(d : ℝ) / 2 ≤ besselZero
  kroger_riesz_one : ∀ lam : ℝ, 0 ≤ lam →
    krogerFactor d * weylConstant d * spec.vol * lam ^ (1 + (d : ℝ) / 2) ≤
      rieszMean spec 1 lam
  voronoi_payne_weinberger : ∀ {ρ : ℝ}, 0 < ρ →
    ∀ P : Finset (EuclideanSpace ℝ (Fin d)), IsMaximalSeparated ρ domain P →
      strictCountingFn spec (Real.pi ^ 2 / (4 * ρ ^ 2)) ≤ P.card
  filonov_ball_lemma : ∀ {r : ℝ}, 0 < r →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin d)),
      (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ domain → IsSeparated (2 * r) Q →
        Q.card ≤ countingFn spec ((besselZero / r) ^ 2)
  szego_weinberger :
    spec.vol * (spec.eig 1) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) + 2) ^ ((d : ℝ) / 2) * unitBallVolume d

/-- **Sharpened `(8 j_d / π)²` Convex Neumann Eigenvalue Ratio Bounds (`∀ d ≥ 2, k ≥ l ≥ 2`)**. -/
def SharpenedConvexNeumannRatioBounds : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d),
    (∀ {l : ℕ}, 2 ≤ l →
      D.spec.eig (l + (l + 1) / 2 - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * D.spec.eig (l - 1)) ∧
    (∀ {l k : ℕ}, 2 ≤ l → l ≤ k →
      (Real.pi / (16 * D.besselZero)) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ (2 / (d : ℝ)) *
          D.spec.eig (l - 1) ≤ D.spec.eig (k - 1) ∧
      D.spec.eig (k - 1) ≤
        (8 * D.besselZero / Real.pi) ^ 2 * ((k : ℝ) / (l : ℝ)) ^ 2 * D.spec.eig (l - 1))

def Claim.sharpenedConvexNeumannRatioBounds_proved : Prop :=
  SharpenedConvexNeumannRatioBounds

/-- **Exact `ζ(3)` / `π²` Multi-Scale Convex Neumann Counting Bound (`∀ d ≥ 2`)**. -/
def MultiScaleConvexNeumannCountingBound : Prop :=
  ∀ {d : ℕ} (D : ConvexNeumannDomain d),
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor d D.besselZero) ∧
    (1 / (1 - (Real.pi / (12 * D.besselZero)) ^ 2 / 2)) * krogerFactor d <
      forestNeumannCountingFactor d D.besselZero

def Claim.multiScaleConvexNeumannCountingBound_proved : Prop :=
  MultiScaleConvexNeumannCountingBound

/-- **Three-Dimensional Convex Neumann Counting Constant Above `141 / 350 > 576 / 1435 > 2 / 5`**. -/
def ThreeDimConvexNeumannCountingRecord : Prop :=
  Complex.besselJ (1 / 2 : ℂ) (Real.pi : ℂ) = 0 ∧
  (141 : ℝ) / 350 < forestNeumannCountingFactor 3 Real.pi ∧
  ∀ (D : ConvexNeumannDomain 3), D.besselZero = Real.pi →
    SatisfiesNeumannPolyaScaled D.spec (forestNeumannCountingFactor 3 Real.pi)

def Claim.threeDimConvexNeumannCountingRecord_proved : Prop :=
  ThreeDimConvexNeumannCountingRecord

end

end TruthMines.Results.PolyaEigenvalueConjecture

end
