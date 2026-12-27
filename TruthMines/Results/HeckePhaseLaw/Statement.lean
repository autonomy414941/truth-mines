module

public import TruthMines.Results.SubWeyl.Statement
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Can a compact Frobenius model recover a real quadratic Hecke phase?

At a prime ideal the target is the full unit complex number. All elements
of the compact model may be tested, so no rule assigning labels to primes
is required. Its scalar measurement has bounded translation rank. The model,
its symmetries and the measurement may change with the real parameter s.

Use the connected part of a compact model. In a connected compact Lie
group the union of the images of circle subgroups is dense. The symmetry
condition excludes nontrivial invariant continuous one-dimensional
characters. It allows a torus with inversion and every connected compact
semisimple group. The tolerance and the Haar mean square defect from unit
modulus are controlled by the same uniform threshold.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckePhaseLaw

open TruthMines.Results.SubWeyl DiscEight Filter Topology MeasureTheory

abbrev Pr := {P : Ideal R // P ≠ ⊥ ∧ P.IsPrime}

def weight (s : ℝ) (p : Pr) : ℝ := ((index p.val : ℝ) ^ s)⁻¹

def Angular (ψ : Ideal R →*₀ ℂ) : Prop :=
  (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
    absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
  (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
  (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
    ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n)

variable {G : Type*} [Group G] [TopologicalSpace G]

def DenseCircles (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Dense {x : G | ∃ a : AddCircle (1 : ℝ) → G,
    Continuous a ∧ (∀ s t, a (s+t) = a s * a t) ∧ x ∈ Set.range a}

def NoInvariantLine (D : Set (ContinuousMulEquiv G G)) : Prop :=
  ∀ χ : G →* ℂ, Continuous χ → (∀ d ∈ D, ∀ x, χ (d x) = χ x) → χ = 1

def RankBound (F : G → ℂ) (r : ℕ) : Prop :=
  ∃ A B : Fin r → C(G, ℂ), ∀ x y, F (x*y) = ∑ i, A i x * B i y

open scoped Classical in
def hits (ψ : Ideal R →*₀ ℂ) (j : ℤ) (s δ : ℝ) (F : G → ℂ) (p : Pr) : ℝ :=
  if ∃ x, ‖F x - ψ p.val ^ j‖ < δ then weight s p else 0

/-- Uniform obstruction, in Dirichlet density, for every nonzero power
of the unramified angular character of discriminant eight. -/
def Claim.phaseLaw : Prop :=
  ∃ ψ : Ideal R →*₀ ℂ, Angular ψ ∧
  ∀ j : ℤ, j ≠ 0 → ∀ r : ℕ, ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ s in 𝓝[>] (1 : ℝ), Summable (weight s) ∧ 0 < ∑' p, weight s p ∧
  ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
  DenseCircles G → ∀ (D : Set (ContinuousMulEquiv G G)), NoInvariantLine D →
  ∀ (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
  ∀ F : G → ℂ, Continuous F → RankBound F r → (∀ d ∈ D, ∀ x, F (d x) = F x) →
  (∫ x, (‖F x‖^2 - 1)^2 ∂μ) < δ →
  (∑' p, hits ψ j s δ F p) < b * ∑' p, weight s p

end TruthMines.Results.HeckePhaseLaw
