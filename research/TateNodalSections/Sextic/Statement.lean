module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Simultaneous stable middle Tate rank of smooth Dwork sextic fourfolds

This is the complete covering hypersurface. The same finite extension
stabilizes the dimensions of the twisted fixed spaces for every prime.
The quantifier over primes is inside the parameter density condition.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateDworkSextic

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def equation {K : Type} [Field K] (t : K) : MvPolynomial (Fin 6) K :=
  (∑ i : Fin 6, MvPolynomial.X i ^ 6) -
    MvPolynomial.C (6 * t) * ∏ i : Fin 6, MvPolynomial.X i

def ideal {K : Type} [Field K] (t : K) : (ProjectiveSpace.scheme (Fin 6) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K (Fin 6)) (equation t)).compl

abbrev sextic {K : Type} [Field K] (t : K) := (ideal t).subschemeι ≫ ProjectiveSpace.projection (Fin 6) K

abbrev fixedSpace {K : Type} [Field K] [PerfectField K] (t : K) (l : ℕ)
    [Fact l.Prime] [NeZero (l : AlgebraicClosure K)] (H : Subgroup (Gal K)) :=
  Representation.invariants
    ((twistedGeometricCohomology K (AlgebraicClosure K) (sextic t) l 4 2).comp H.subtype)

/-- The nondegenerate algebraic pairing test. Each nonzero fixed vector has
nonzero restriction to an actual irreducible closed surface. Geometric
surfaces suffice, since one can take the trace from a finite field of
definition. No abstract cycle predicate or axiom is used. -/
def Detected {K : Type} [Field K] [PerfectField K] (t : K) (l : ℕ)
    [Fact l.Prime] [NeZero (l : AlgebraicClosure K)] (H : Subgroup (Gal K)) : Prop :=
  ∀ x ∈ fixedSpace t l H, x ≠ 0 →
    ∃ (S : Scheme.{0}) (i : S ⟶ geometricScheme K (AlgebraicClosure K) (sextic t)),
      IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = 2 ∧
      cohomPullback ℚ_[l] i 4 x ≠ 0

def StableRank (t : ℚ) : Prop :=
  t ^ 6 ≠ 1 ∧ ∃ H₀ : Subgroup (Gal ℚ), H₀.FiniteIndex ∧
    ∀ l : ℕ, ∀ [Fact l.Prime], ∀ H : Subgroup (Gal ℚ), H.FiniteIndex → H ≤ H₀ →
      Module.finrank ℚ_[l] (fixedSpace t l H) = 1171 ∧
      fixedSpace t l H = fixedSpace t l H₀ ∧ Detected t l H

def box (B : ℕ) := Finset.Icc (-(B : ℤ)) (B : ℤ)

def integerFraction (B : ℕ) : ℝ := by
  classical
  exact (((box B).filter fun t : ℤ => StableRank (t : ℚ)).card : ℝ) / ((box B).card : ℝ)

def ratioFraction (B : ℕ) : ℝ := by
  classical
  let pairs := (box B).product (box B)
  exact ((pairs.filter fun x : ℤ × ℤ => x.2 ≠ 0 ∧ StableRank ((x.1 : ℚ) / (x.2 : ℚ))).card : ℝ) /
    (pairs.card : ℝ)

/-- Two distinct families of arithmetic specializations of the full fourfold. -/
def Claim.stableSexticRank : Prop :=
  Tendsto integerFraction atTop (nhds 1) ∧ Tendsto ratioFraction atTop (nhds 1)

def StrongAt {p : ℕ} [Fact p.Prime] (t : ZMod p) : Prop :=
  t ≠ 0 ∧ t ^ 6 ≠ 1 ∧
    ∀ l : ℕ, ∀ [Fact l.Prime], ∀ [NeZero (l : AlgebraicClosure (ZMod p))],
      ∀ H : Subgroup (Gal (ZMod p)), H.FiniteIndex → Detected t l H

def primeFraction (p : ℕ) [Fact p.Prime] : ℝ := by
  classical
  exact ((Finset.univ.filter fun t : ZMod p => StrongAt t).card : ℝ) / (p : ℝ)

/-- The algebraic pairing criterion on every residue extension, with both
quantifiers over extension and coefficient prime inside the counting test. -/
def Claim.finiteFieldTate : Prop :=
  Tendsto (fun p : ℕ => if h : Nat.Prime p then
    letI : Fact p.Prime := ⟨h⟩
    primeFraction p else (1 : ℝ)) atTop (nhds 1)

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance nineteenPrime : Fact (Nat.Prime 19) := ⟨by decide⟩

def Claim.twoFullFourfolds : Prop :=
  StrongAt (2 : ZMod 5) ∧ StrongAt (2 : ZMod 19)

end TruthMines.Results.TateDworkSextic
