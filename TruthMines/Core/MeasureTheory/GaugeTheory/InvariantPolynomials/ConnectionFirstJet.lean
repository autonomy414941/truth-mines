module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/-!
# The first-order Utiyama reduction in formal coordinates

In a local trivialization a first connection jet consists of a
connection coefficient A and its first coordinate derivative D.
The kernel of the projection of the second gauge-jet group to the
zeroth gauge-jet group acts on (A,D) by the inhomogeneous connection
transformation. In logarithmic coordinates on the identity-valued
second jets, the first derivatives η and the symmetric second
derivatives ζ give the action below, including the half-bracket term
from the degree-two logarithmic differential.

This is the formal fiber calculation in Kolář--Michor--Slovák,
*Natural Operations in Differential Geometry*, §52.1--52.3,
in particular Proposition 52.3. We prove the orbit and factorization
statements, not a global theorem about bundles or higher jets.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

/-- First connection jet in a trivialization; D i j is the
coordinate derivative in direction i of the j-th coefficient. -/
@[ext] structure ConnectionFirstJet (I L : Type*) where
  A : I → L
  D : I → I → L

/-- Logarithmic identity-valued second gauge jets; the degree-two
Taylor coefficient is symmetric in its coordinate indices. -/
structure IdentityGaugeSecondJet (I L : Type*) where
  first : I → L
  second : I → I → L
  symmetric : ∀ i j, second i j = second j i

variable {I L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The inhomogeneous first-connection-jet action of an
identity-valued second gauge jet (logarithmic coordinates). -/
def gaugeFirstJetAct (u : IdentityGaugeSecondJet I L) (J : ConnectionFirstJet I L) :
    ConnectionFirstJet I L where
  A i := J.A i - u.first i
  D i j := J.D i j + ⁅u.first i,J.A j⁆ -
    (1/2 : ℝ) • ⁅u.first i,u.first j⁆ - u.second i j

/-- Degree-two Baker--Campbell--Hausdorff composition, with v acting
after u in the connection-action convention. -/
def gaugeSecondJetCompose (v u : IdentityGaugeSecondJet I L) :
    IdentityGaugeSecondJet I L where
  first i := u.first i + v.first i
  second i j := u.second i j + v.second i j +
    (1/2 : ℝ) • (⁅v.first i,u.first j⁆ - ⁅u.first i,v.first j⁆)
  symmetric i j := by
    rw [u.symmetric i j,v.symmetric i j,
      ← lie_skew (v.first j) (u.first i), ← lie_skew (u.first j) (v.first i)]
    module

/-- The inverse of an identity-valued gauge jet in logarithmic coordinates. -/
def gaugeSecondJetInverse (u : IdentityGaugeSecondJet I L) :
    IdentityGaugeSecondJet I L where
  first i := -u.first i
  second i j := -u.second i j
  symmetric i j := by rw [u.symmetric i j]

/-- Composition acts exactly as the two successive inhomogeneous
connection transformations. -/
theorem gaugeFirstJetAct_compose (v u : IdentityGaugeSecondJet I L)
    (J : ConnectionFirstJet I L) :
    gaugeFirstJetAct (gaugeSecondJetCompose v u) J =
      gaugeFirstJetAct v (gaugeFirstJetAct u J) := by
  apply ConnectionFirstJet.ext
  · funext i
    simp only [gaugeFirstJetAct,gaugeSecondJetCompose]
    abel
  · funext i j
    simp only [gaugeFirstJetAct,gaugeSecondJetCompose,add_lie,lie_add,lie_sub]
    module

@[simp] theorem gaugeFirstJetAct_inverse (u : IdentityGaugeSecondJet I L)
    (J : ConnectionFirstJet I L) :
    gaugeFirstJetAct (gaugeSecondJetInverse u) (gaugeFirstJetAct u J) = J := by
  apply ConnectionFirstJet.ext
  · funext i
    simp only [gaugeFirstJetAct,gaugeSecondJetInverse]
    abel
  · funext i j
    simp only [gaugeFirstJetAct,gaugeSecondJetInverse,neg_lie,lie_neg,lie_sub]
    module

/-- The actual skew curvature matrix of a connection first jet. -/
def firstJetCurvature (J : ConnectionFirstJet I L) (i j : I) : L :=
  J.D i j - J.D j i + ⁅J.A i,J.A j⁆

omit [LieAlgebra ℝ L] in
theorem firstJetCurvature_skew (J : ConnectionFirstJet I L) (i j : I) :
    firstJetCurvature J j i = -firstJetCurvature J i j := by
  simp only [firstJetCurvature]
  rw [← lie_skew (J.A j) (J.A i)]
  abel

/-- Curvature is unchanged by the full inhomogeneous kernel action,
including the quadratic bracket term. -/
theorem firstJetCurvature_gaugeFirstJetAct (u : IdentityGaugeSecondJet I L)
    (J : ConnectionFirstJet I L) (i j : I) :
    firstJetCurvature (gaugeFirstJetAct u J) i j = firstJetCurvature J i j := by
  simp only [firstJetCurvature,gaugeFirstJetAct,sub_lie,lie_sub]
  rw [u.symmetric j i, ← lie_skew (u.first j) (J.A i),
    ← lie_skew (u.first j) (u.first i)]
  module

/-- Skew curvature arrays on the coordinate tangent basis. In
characteristic zero these have zero diagonal as well. -/
abbrev AlternatingCurvature (I L : Type*) [AddCommGroup L] :=
  {F : I → I → L // ∀ i j, F j i = -F i j}

def formalJetCurvature (J : ConnectionFirstJet I L) : AlternatingCurvature I L :=
  ⟨firstJetCurvature J,firstJetCurvature_skew J⟩

/-- The normal representative has zero connection coefficient and
pure antisymmetric first derivative, equal to one half the curvature. -/
def curvatureNormalJet (F : AlternatingCurvature I L) : ConnectionFirstJet I L where
  A _ := 0
  D i j := (1/2 : ℝ) • F.val i j

@[simp] theorem formalJetCurvature_normalJet (F : AlternatingCurvature I L) :
    formalJetCurvature (curvatureNormalJet F) = F := by
  apply Subtype.ext
  funext i j
  change (1/2 : ℝ) • F.val i j - (1/2 : ℝ) • F.val j i + ⁅(0:L),0⁆ = F.val i j
  rw [F.property i j,zero_lie,add_zero]
  module

/-- The unique first and symmetric-second logarithmic coefficients
which remove the connection coefficient and its symmetric derivative. -/
def firstJetNormalizingGauge (J : ConnectionFirstJet I L) : IdentityGaugeSecondJet I L where
  first := J.A
  second i j := (1/2 : ℝ) • (J.D i j + J.D j i)
  symmetric i j := by rw [add_comm]

/-- Every connection jet has an actual kernel-gauge transform into
the canonical curvature representative. -/
theorem gaugeFirstJetAct_normalize (J : ConnectionFirstJet I L) :
    gaugeFirstJetAct (firstJetNormalizingGauge J) J =
      curvatureNormalJet (formalJetCurvature J) := by
  apply ConnectionFirstJet.ext
  · funext i
    simp [gaugeFirstJetAct,firstJetNormalizingGauge,curvatureNormalJet]
  · funext i j
    simp only [gaugeFirstJetAct,firstJetNormalizingGauge,curvatureNormalJet,
      formalJetCurvature,firstJetCurvature]
    module

/-- Utiyama's first-order formal fiber statement: two connection
jets have equal curvature exactly when they lie in the same orbit
of the identity-valued second gauge-jet kernel. -/
theorem formalJetCurvature_eq_iff_gaugeFirstJetAct
    (J K : ConnectionFirstJet I L) :
    formalJetCurvature J = formalJetCurvature K ↔
      ∃ u : IdentityGaugeSecondJet I L, gaugeFirstJetAct u J = K := by
  constructor
  · intro h
    refine ⟨gaugeSecondJetCompose (gaugeSecondJetInverse (firstJetNormalizingGauge K))
      (firstJetNormalizingGauge J),?_⟩
    rw [gaugeFirstJetAct_compose,gaugeFirstJetAct_normalize,h,
      ← gaugeFirstJetAct_normalize K,gaugeFirstJetAct_inverse]
  · rintro ⟨u,rfl⟩
    apply Subtype.ext
    funext i j
    exact (firstJetCurvature_gaugeFirstJetAct u J i j).symm

/-- Every scalar (or arbitrary target-valued) function on first
connection jets invariant under the identity-valued second gauge
jets factors uniquely through the genuine curvature map. -/
theorem firstJetInvariant_iff_unique_curvatureFactorization {T : Type*}
    (f : ConnectionFirstJet I L → T) :
    (∀ u J, f (gaugeFirstJetAct u J) = f J) ↔
      ∃! h : AlternatingCurvature I L → T, ∀ J, f J = h (formalJetCurvature J) := by
  constructor
  · intro hf
    refine ⟨fun F ↦ f (curvatureNormalJet F), ?_, ?_⟩
    · intro J
      change f J = f (curvatureNormalJet (formalJetCurvature J))
      rw [← gaugeFirstJetAct_normalize J,hf]
    · intro g hg
      funext F
      simpa using (hg (curvatureNormalJet F)).symm
  · rintro ⟨h,hf,_⟩ u J
    rw [hf,hf]
    congr 1
    exact (formalJetCurvature_eq_iff_gaugeFirstJetAct J (gaugeFirstJetAct u J)).mpr
      ⟨u,rfl⟩ |>.symm

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
