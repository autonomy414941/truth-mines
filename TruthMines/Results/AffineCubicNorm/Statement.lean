module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
Scalar reduction for one full orbit in the affine group. Group-ring
elements are coefficient arrays indexed by a translation and a dilation.
The nonlinear representation is evaluated in the deleted permutation
basis. The claims do not assume an integral block decomposition.
-/

@[expose] public section

namespace TruthMines.Results.AffineCubicNorm

open scoped Padic Matrix

noncomputable section

abbrev Series (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

abbrev Character (p : ℕ) [Fact p.Prime] (F : Type) [Field F] :=
  Fˣ →* (AlgebraicClosure ℚ_[p])ˣ

/-- The coefficient array at (a,b) corresponds to the map x ↦ a + b*x. -/
abbrev ArrayEntry (p : ℕ) [Fact p.Prime] (F : Type) [Field F] :=
  F → Fˣ → Series p

abbrev Input (p : ℕ) [Fact p.Prime] (F : Type) [Field F] (m : ℕ) :=
  Matrix (Fin m) (Fin m) (ArrayEntry p F)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]

/-- The integral ring obtained by adjoining the character values. -/
abbrev Coeff (ω : Character p F) :=
  Algebra.adjoin ℤ_[p] (Set.range (fun b : Fˣ => (ω b).val))

def root (ω : Character p F) (b : Fˣ) : Coeff ω :=
  ⟨(ω b).val, Algebra.subset_adjoin ⟨b, rfl⟩⟩

variable [Fintype F] [DecidableEq F] {m : ℕ}

/-- Linear character χᵢ(a,b) = ω(b)⁻ⁱ on the affine group. -/
def linear (ω : Character p F) (i : ℕ) (x : ArrayEntry p F) : PowerSeries (Coeff ω) :=
  ∑ a : F, ∑ b : Fˣ, PowerSeries.C (root ω b⁻¹ ^ i) *
    PowerSeries.map (algebraMap ℤ_[p] (Coeff ω)) (x a b)

/-- Entry in row u, column v on the basis vectors [v] - [0]. -/
def entry (x : ArrayEntry p F) (u v : Fˣ) : Series p :=
  ∑ a : F, ∑ b : Fˣ, x a b *
    ((if u.val = a + b.val * v.val then 1 else 0) -
     (if u.val = a then 1 else 0))

def linearDet (ω : Character p F) (i : ℕ) (A : Input p F m) : PowerSeries (Coeff ω) :=
  (Matrix.of fun j k => linear ω i (A j k)).det

def deletedDet (A : Input p F m) : Series p :=
  (Matrix.of fun j k : Fin m × Fˣ => entry (A j.1 k.1) j.2 k.2).det

def scalarDet (x : ArrayEntry p F) : Series p :=
  (Matrix.of fun u v : Fˣ => entry x u v).det

/-- Exactly one nonunit orbit of size three, with the prescribed shape
of its representative. The two conjugate identities follow by Frobenius. -/
def SingleOrbit (ω : Character p F) (L i : ℕ) (A : Input p F m) : Prop :=
  let d := p ^ 3 - 1
  let j := p * i % d
  let k := p * j % d
  i < d ∧ j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ p * k % d = i ∧
    (∃ c u : PowerSeries (Coeff ω), IsUnit u ∧
      linearDet ω i A = (p : PowerSeries (Coeff ω)) ^ 3 * c + PowerSeries.X ^ L * u) ∧
    ∀ h : ℕ, h < d → h ≠ i → h ≠ j → h ≠ k → IsUnit (linearDet ω h A)

/-- Reduction modulo (p^6, T^L). -/
def SameLayer (L : ℕ) (x y : Series p) : Prop :=
  ∃ b c : Series p, x - y = (p : Series p) ^ 6 * b + PowerSeries.X ^ L * c

/-- A single element must have the prescribed linear values exactly
and the same nonlinear determinant modulo the two-layer ideal. -/
def ScalarLift (ω : Character p F) (L : ℕ) (A : Input p F m) : Prop :=
  ∃ x : ArrayEntry p F,
    (∀ h : ℕ, h < p ^ 3 - 1 → linear ω h x = linearDet ω h A) ∧
    SameLayer L (deletedDet A) (scalarDet x)

def PositiveRange (p L : ℕ) : Prop :=
  p % 3 = 1 ∨ (p = 3 ∧ L ≤ 9) ∨ (p % 3 = 2 ∧ L ≤ 12)

/-- The complementary failure range already occurs with matrix size two
on the orbit of the first character, and the other linear values equal 1. -/
def Claim.cutoff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = p ^ 3 → ∀ ω : Character p F, Function.Injective ω →
    ∀ L : ℕ, 0 < L →
      (PositiveRange p L → ∀ (m : ℕ), 0 < m → ∀ (i : ℕ) (A : Input p F m),
        SingleOrbit ω L i A → ScalarLift ω L A) ∧
      (¬PositiveRange p L → ∃ A : Input p F 2,
        SingleOrbit ω L 1 A ∧ ¬ScalarLift ω L A ∧
        ∀ h : ℕ, h < p ^ 3 - 1 → h ≠ 1 → h ≠ p → h ≠ p ^ 2 → linearDet ω h A = 1)

def DyadicExample (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  Fintype.card K = 8 ∧ ∃ (ω : Character 2 K) (A : Input 2 K 2),
    Function.Injective ω ∧ SingleOrbit ω 13 1 A ∧ ¬ScalarLift ω 13 A ∧
    (∀ h : ℕ, h < 7 → h ≠ 1 → h ≠ 2 → h ≠ 4 → linearDet ω h A = 1) ∧
    SameLayer 13 (deletedDet A)
      (32 * PowerSeries.X ^ 7 + 32 * PowerSeries.X ^ 11 + 40 * PowerSeries.X ^ 12)

/-- Existence in the original group-ring coordinates at the first
dyadic failure, including the full truncated determinant. -/
def Claim.dyadic : Prop :=
  ∃ (K : Type) (f : Field K) (t : Fintype K) (e : DecidableEq K), @DyadicExample K f t e

/-! ### A full orbit of arbitrary degree -/

def orbitIndex (p f i : ℕ) (j : Fin f) : ℕ := p ^ j.val * i % (p ^ f - 1)

def FullOrbit (ω : Character p F) (f L i : ℕ) (A : Input p F m) : Prop :=
  i < p ^ f - 1 ∧ Function.Injective (orbitIndex p f i) ∧
    (∃ c u : PowerSeries (Coeff ω), IsUnit u ∧ linearDet ω i A =
      (p : PowerSeries (Coeff ω)) ^ f * c + PowerSeries.X ^ L * u) ∧
    ∀ h : ℕ, h < p ^ f - 1 → (∀ j, h ≠ orbitIndex p f i j) → IsUnit (linearDet ω h A)

def FullScalarLift (ω : Character p F) (f L : ℕ) (A : Input p F m) : Prop :=
  ∃ x : ArrayEntry p F,
    (∀ h : ℕ, h < p ^ f - 1 → linear ω h x = linearDet ω h A) ∧
    ∃ b c : Series p, deletedDet A - scalarDet x =
      (p : Series p) ^ (2 * f) * b + PowerSeries.X ^ L * c

def AllLengths (p f : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ f →
    ∀ ω : Character p F, Function.Injective ω → ∀ L m i : ℕ, 0 < L → 0 < m →
      ∀ A : Input p F m, FullOrbit ω f L i A → FullScalarLift ω f L A

/-- Every prescription of the first f-1 coefficients occurs at a degree-f
element of the residue field extension. -/
def IrreducibleTranslates (p f : ℕ) [Fact p.Prime] : Prop :=
  ∀ P : Polynomial (ZMod p), P.Monic → P.natDegree = f →
    ∃ a : ZMod p, Irreducible (P + Polynomial.C a)

/-- A criterion independent of the power series length and matrix size. -/
def Claim.allDegrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ f : ℕ, 3 ≤ f → IrreducibleTranslates p f → AllLengths p f

/-- The quartic assertion is unconditional, including the residue
characteristics where the translate criterion fails. -/
def Claim.quartic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], AllLengths p 4

end

end TruthMines.Results.AffineCubicNorm
