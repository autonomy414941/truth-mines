module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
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

abbrev Qbar := AlgebraicClosure ℚ
abbrev Gal := Qbar ≃ₐ[ℚ] Qbar

def equation (t : ℚ) : MvPolynomial (Fin 6) ℚ :=
  (∑ i : Fin 6, MvPolynomial.X i ^ 6) -
    MvPolynomial.C (6 * t) * ∏ i : Fin 6, MvPolynomial.X i

def ideal (t : ℚ) : (ProjectiveSpace.scheme (Fin 6) ℚ).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous ℚ (Fin 6)) (equation t)).compl

abbrev sextic (t : ℚ) := (ideal t).subschemeι ≫ ProjectiveSpace.projection (Fin 6) ℚ

abbrev fixedSpace (t : ℚ) (l : ℕ) [Fact l.Prime] (H : Subgroup Gal) :=
  Representation.invariants
    ((twistedGeometricCohomology ℚ Qbar (sextic t) l 4 2).comp H.subtype)

def StableRank (t : ℚ) : Prop :=
  t ^ 6 ≠ 1 ∧ ∃ H₀ : Subgroup Gal, H₀.FiniteIndex ∧
    ∀ l : ℕ, ∀ [Fact l.Prime], ∀ H : Subgroup Gal, H.FiniteIndex → H ≤ H₀ →
      Module.finrank ℚ_[l] (fixedSpace t l H) = 1171 ∧
      fixedSpace t l H = fixedSpace t l H₀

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

end TruthMines.Results.TateDworkSextic
