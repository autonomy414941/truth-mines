module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Regulators

/-!
# Statements for Prime-Degree Number Field Recognition by One Log-Unit Length

Declares the real and `p`-adic quadratic log-unit length forms (`lengthSq`, `localLengthSq`),
the Euclidean log-unit lattice (`logVector`, `logLattice`), and the five main recognition
claims (`Claim.single_length`, `Claim.isometry`, `Claim.local_nonzero`,
`Claim.single_local_length`, `Claim.local_recognition`).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths

open NumberField Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

/-- The element of the number field underlying a global unit. -/
def unitVal (u : (𝓞 F)ˣ) : F := (u.val : F)

/-- Squared Euclidean length of the log vector. Complex embeddings
are counted individually, so each conjugate pair contributes twice. -/
def lengthSq (u : (𝓞 F)ˣ) : ℝ :=
  ∑ σ : F →+* ℂ, (Real.log ‖σ (unitVal u)‖) ^ 2

/-- Full vector of logarithms, with one coordinate per embedding. -/
def logVector (u : (𝓞 F)ˣ) : EuclideanSpace ℝ (F →+* ℂ) :=
  WithLp.toLp 2 fun σ => Real.log ‖σ (unitVal u)‖

/-- The log-unit lattice with its induced Euclidean distance. -/
def logLattice (F : Type) [Field F] [NumberField F] : Set (EuclideanSpace ℝ (F →+* ℂ)) :=
  Set.range (logVector (F := F))

/-- The sum of the squared local norm logarithms divided at each
prime by its local degree. The sum is over all prime ideals over p. -/
def localLengthSq (p : ℕ) [Fact p.Prime] (u : (𝓞 F)ˣ) : ℚ_[p] :=
  ∑ᶠ v : PrimeAbove F p, (localNormLog (unitVal u) v) ^ 2 / (FinPlace.deg v.val : ℚ_[p])

/-- A common nonzero length of one unit in each field determines an
isomorphism class among all prime-degree number fields. -/
def Claim.single_length : Prop :=
  ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L],
    (Module.finrank ℚ F).Prime → (Module.finrank ℚ L).Prime →
    ∀ (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ),
      lengthSq u ≠ 0 → lengthSq u = lengthSq v → Nonempty (F ≃ₐ[ℚ] L)

/-- Cruz's isometry conjecture in prime degree. Even an isometric
embedding suffices. The target need not be totally real. -/
def Claim.isometry : Prop :=
  ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyReal F],
    (Module.finrank ℚ F).Prime → (Module.finrank ℚ L).Prime →
    ∀ {e : logLattice F → logLattice L}, Isometry e → Nonempty (F ≃ₐ[ℚ] L)

/-- Nonvanishing of the projected local trace form at any prime with at least two places above it. -/
def Claim.local_nonzero : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime],
    (Module.finrank ℚ F).Prime →
    ∀ (u : (𝓞 F)ˣ), ¬ IsOfFinOrder u → Nontrivial (PrimeAbove F p) →
      localLengthSq p u ≠ 0

/-- A common nonzero value of the quadratic form in the local norm
logarithms, at just one prime, identifies a prime-degree number field. -/
def Claim.single_local_length : Prop :=
  ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L],
    (Module.finrank ℚ F).Prime → (Module.finrank ℚ L).Prime →
    ∀ (p : ℕ) [Fact p.Prime] (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ),
      localLengthSq p u ≠ 0 → localLengthSq p u = localLengthSq p v →
      Nonempty (F ≃ₐ[ℚ] L)

/-- If at least two primes of F lie over p, any nontorsion unit works.
There is no splitting hypothesis on L. -/
def Claim.local_recognition : Prop :=
  ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L],
    (Module.finrank ℚ F).Prime → (Module.finrank ℚ L).Prime →
    ∀ (p : ℕ) [Fact p.Prime] (u : (𝓞 F)ˣ) (v : (𝓞 L)ˣ),
      ¬ IsOfFinOrder u → Nontrivial (PrimeAbove F p) →
      localLengthSq p u = localLengthSq p v → Nonempty (F ≃ₐ[ℚ] L)

end TruthMines.Results.UnitLengths
