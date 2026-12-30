module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Simultaneous middle Tate classes of number-field hypersurfaces

Arithmetic statement for integral equations over the rationals. The middle Tate
space is the actual pullback from projective space, even after finite extension.
Integral coefficients use the cyclotomic action on the native adic cohomology.
The zero locus carries its reduced structure. The separate Jacobian condition
on the equation ensures this agrees with the hypersurface scheme.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateNodalSections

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

def geometricInclusion (a : Coeffs r d) :
    geometricScheme ℚ Qbar (structureMap a) ⟶ geometricScheme ℚ Qbar (base r) :=
  Limits.pullback.map (structureMap a) (fieldSpecMap ℚ Qbar) (base r)
    (fieldSpecMap ℚ Qbar) (hypersurfaceIdeal a).subschemeι (𝟙 _) (𝟙 _)
    (by simp [structureMap]) (by simp)

variable (a : Coeffs r d) (l : ℕ) [Fact l.Prime]

/-- Actual twisted fixed subspace after restriction to H. -/
abbrev fixedSpace (H : Subgroup Gal) :=
  Representation.invariants ((twistedGeometricCohomology ℚ Qbar (structureMap a) l (2 * r) (r : ℤ)).comp
    H.subtype)

def AmbientMiddle : Prop :=
  ∀ H : Subgroup Gal, H.FiniteIndex →
    Module.finrank ℚ_[l] (fixedSpace a l H) = 1 ∧
    fixedSpace a l H = LinearMap.range
      (cohomPullback ℚ_[l] (geometricInclusion a) (2 * r))

/-- The integral version, including primes dividing d. -/
def IntegralAmbientMiddle : Prop :=
  ∀ H : Subgroup Gal, H.FiniteIndex →
    ∀ x : (geometricScheme ℚ Qbar (structureMap a)).EllAdicCohomology l (2 * r),
    (∀ σ : H, (((geometricCyclotomicCharacter ℚ Qbar l σ.val) ^ r : ℤ_[l]ˣ) : ℤ_[l]) •
      geometricCohomologyRepresentation ℚ Qbar (structureMap a) ℤ_[l] (2 * r) σ.val x = x) ↔
    x ∈ LinearMap.range (cohomPullback ℤ_[l] (geometricInclusion a) (2 * r))

/-- The universal quantifier over primes is inside the property being counted. -/
def Good (b : Coeffs r d) : Prop :=
  Nonsingular b ∧ ∀ p : ℕ, ∀ [Fact p.Prime], AmbientMiddle b p ∧ IntegralAmbientMiddle b p

def box (r d B : ℕ) : Finset (Coeffs r d) :=
  Fintype.piFinset fun _ : Exponents r d => Finset.Icc (-(B : ℤ)) (B : ℤ)

def fraction (r d B : ℕ) : ℝ := by
  classical
  exact (((box r d B).filter Good).card : ℝ) / ((box r d B).card : ℝ)

/-- Density one as the coefficient height grows, for each fixed dimension and degree. -/
def Claim.simultaneousTate : Prop :=
  ∀ r d : ℕ, 2 ≤ r → 3 ≤ d → Tendsto (fraction r d) atTop (nhds 1)

/-- The coordinate r-plane defined by the last r+1 coordinates. -/
def ContainsPlane (b : Coeffs r d) : Prop :=
  ∀ x : Vars r → Qbar, (∀ i : Vars r, r < i.val → x i = 0) →
    MvPolynomial.aeval x (form b) = 0

/-- One fixed rank-two fiber admits rank-one approximants to arbitrary finite
precision at every finite list of places. No change of the reference fiber is allowed. -/
def Claim.finiteProbes : Prop :=
  ∀ r d : ℕ, 2 ≤ r → 4 ≤ d → Even d →
    ∃ b : Coeffs r d, Nonsingular b ∧ ContainsPlane b ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], ∀ H : Subgroup Gal, H.FiniteIndex →
        Module.finrank ℚ_[p] (fixedSpace b p H) = 2) ∧
      ∀ M : ℕ, 0 < M → ∃ c : Coeffs r d, Good c ∧ ∀ i, (M : ℤ) ∣ c i - b i

end TruthMines.Results.TateNodalSections
