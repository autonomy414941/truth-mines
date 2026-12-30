module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Agreement on a dense set does not suffice for Brauer–Nesbitt across primes

The two middle representations come from different actual hypersurfaces.
No Frobenius compatibility between the two varieties is asserted. Density is
specified using all finite sets of algebraic numbers in the Krull topology.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateDenseTrace

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Vars (r : ℕ) := Fin (2 * r + 2)
abbrev Exponents (r d : ℕ) :=
  {e : Vars r → Fin (d + 1) // ∑ i, (e i).val = d}
abbrev Coeffs (r d : ℕ) := Exponents r d → ℤ
abbrev Qbar := AlgebraicClosure ℚ
abbrev Gal := Qbar ≃ₐ[ℚ] Qbar

variable {r d : ℕ}

/-- All degree-d monomials, each indexed once. -/
def form (a : Coeffs r d) : MvPolynomial (Vars r) ℚ :=
  ∑ e, MvPolynomial.C (a e : ℚ) * ∏ i, MvPolynomial.X i ^ (e.val i).val

/-- Smooth over the algebraic closure, checked on every nonzero affine representative. -/
def Nonsingular (a : Coeffs r d) : Prop :=
  ∀ x : Vars r → Qbar, x ≠ 0 →
    MvPolynomial.aeval x (form a) = 0 →
    ∃ i : Vars r, MvPolynomial.aeval x (MvPolynomial.pderiv i (form a)) ≠ 0

abbrev ambient (r : ℕ) := ProjectiveSpace.scheme (Vars r) ℚ
abbrev base (r : ℕ) := ProjectiveSpace.projection (Vars r) ℚ

def hypersurfaceIdeal (a : Coeffs r d) : (ambient r).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous ℚ (Vars r)) (form a)).compl

abbrev structureMap (a : Coeffs r d) :=
  (hypersurfaceIdeal a).subschemeι ≫ base r

variable (a : Coeffs r d) (l : ℕ) [Fact l.Prime]

abbrev Space :=
  RationalEllAdicCohomology (geometricScheme ℚ Qbar (structureMap a)) l (2*r)

abbrev action :=
  twistedGeometricCohomology ℚ Qbar (structureMap a) l (2*r) (r : ℤ)

def fixedRank (H : Subgroup Gal) : ℕ :=
  Module.finrank ℚ_[l] (Representation.invariants ((action a l).comp H.subtype))

def SemisimpleOn (H : Subgroup Gal) : Prop :=
  ∀ P : Submodule ℚ_[l] (Space a l),
    (∀ g : H, ∀ x ∈ P, action a l g.val x ∈ P) →
      ∃ Q : Submodule ℚ_[l] (Space a l), IsCompl P Q ∧
        ∀ g : H, ∀ x ∈ Q, action a l g.val x ∈ Q

def HasPolynomial (g : Gal) (f : Polynomial ℚ) : Prop :=
  ∃ _hf : FiniteDimensional ℚ_[l] (Space a l),
    LinearMap.charpoly (action a l g) = f.map (algebraMap ℚ ℚ_[l])

variable (b : Coeffs r d) (p : ℕ) [Fact p.Prime]

def Agrees (g : Gal) : Prop :=
  ∃ f : Polynomial ℚ, HasPolynomial a l g f ∧ HasPolynomial b p g f

/-- Marked agreement to arbitrary finite precision, for arbitrarily
congruent hypersurfaces, with the whole sample failing on a two-letter word. -/
def Claim.denseComparison : Prop :=
  ∀ (r d : ℕ), 2 ≤ r → 4 ≤ d → Even d →
    ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime], l ≠ p →
      ∃ b : Coeffs r d, Nonsingular b ∧
        ∀ M : ℕ, 0 < M →
          ∃ a : Coeffs r d, Nonsingular a ∧ (∀ i, (M : ℤ) ∣ a i - b i) ∧
            ∃ H : Subgroup Gal, H.FiniteIndex ∧ H.index ≤ 4 ∧
              fixedRank a l H = 1 ∧ fixedRank b p H = 2 ∧
              SemisimpleOn a l H ∧ SemisimpleOn b p H ∧
              (∀ g : H, ∀ s : Finset Qbar,
                ∃ h : H, (∀ x ∈ s, h.val x = g.val x) ∧ Agrees a l b p h.val) ∧
              ∃ h k : H, Agrees a l b p h.val ∧ Agrees a l b p k.val ∧
                ¬ Agrees a l b p (h.val * k.val)

end TruthMines.Results.TateDenseTrace
