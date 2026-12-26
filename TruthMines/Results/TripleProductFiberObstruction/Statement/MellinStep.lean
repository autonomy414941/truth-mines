/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Channels
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Hankel

/-!
# The second fiber operation in Mellin coordinates

Use (9.0.4) in arXiv:2608.09446v2 as an equality of L² classes,
with all the scalar multiplicities still present. The first circle
is the unramified part of the Mellin character, and the second is
an unramified twist of the auxiliary GL₂. Their Fourier coefficients
have indices m and L respectively. The inverse Whittaker frame on
the input has label p⁻¹.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory

abbrev Torus := Circle × Circle

def torusMass : Measure Torus :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

scoped instance : Measure.IsHaarMeasure torusMass := by unfold torusMass; infer_instance

scoped instance : IsProbabilityMeasure torusMass := by
  constructor
  exact Measure.haarMeasure_self (K₀ := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩)

def frequency (L m : ℤ) (z : Torus) : ℂ := (z.1 : ℂ)^m * (z.2 : ℂ)^L

variable {U : Type} [MeasurableSpace U]

/-- One Plancherel section for each coefficient of the two circles,
independently for each angular character. No summability between
different angular characters will be used. -/
abbrev Table (μ : Measure Label) (ν : Measure U) := Channel → Sections μ ν

abbrev Wave (ν : Measure U) := Lp (Multiplicity ν) 2 torusMass

def coefficient {ν : Measure U} (f : Wave ν) (L m : ℤ) : Multiplicity ν :=
  ∫ z, frequency (-L) (-m) z • f z ∂torusMass

variable {μ : Measure Label} {ν : Measure U}

/-- Relation of the physical determinant coefficients to the Mellin
wave in one angular channel. Use the Bochner integral in L²(U). -/
def Expands (v : Table μ ν) (χ : Angular) (F : Label → Wave ν) : Prop :=
  ∀ L m, ∀ᵐ p ∂μ, v ⟨L,m,χ⟩ p = coefficient (F p) L m

/-- On the principal-series patch of the auxiliary GL₂ the Rankin
factor in (9.0.4) splits as two twists. The spectral identity is
required for each character separately, up to any null sets. -/
def HankelStep (D : InducingData) (v w : Table μ ν) : Prop :=
  ∀ χ : Angular, ∃ F H : Label → Wave ν, Expands v χ⁻¹ F ∧ Expands w χ H ∧
    ∀ᵐ p ∂μ, ∀ᵐ z ∂torusMass, H p z =
      symbol D Angular.char p (χ,z) • F p⁻¹ z⁻¹

end TruthMines.Results.TripleProductFiberObstruction.Chart
