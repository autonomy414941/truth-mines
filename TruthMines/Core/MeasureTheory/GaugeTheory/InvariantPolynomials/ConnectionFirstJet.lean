module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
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

This is the set-level formal fiber calculation in Kolář--Michor--Slovák,
*Natural Operations in Differential Geometry*, §52.1--52.3,
in particular Proposition 52.3. We prove the orbit and factorization
statements and residual coordinate/color equivariance, not a global
theorem about smooth principal bundles or higher jets.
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

/-- Alternating curvature arrays on the coordinate tangent basis:
zero diagonal and antisymmetry, even for coefficients of characteristic two. -/
abbrev AlternatingCurvature (I L : Type*) [AddCommGroup L] :=
  {F : I → I → L // (∀ i, F i i = 0) ∧ ∀ i j, F j i = -F i j}

def formalJetCurvature (J : ConnectionFirstJet I L) : AlternatingCurvature I L :=
  ⟨firstJetCurvature J,fun i ↦ by simp [firstJetCurvature],firstJetCurvature_skew J⟩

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
  rw [F.property.2 i j,zero_lie,add_zero]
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

section Residual

variable [Fintype I]

/-- Coordinate transformation of a first connection jet by a
coordinate second jet. Q is its first derivative, H its second
derivative; the latter is symmetric in its two source indices.
All actual invertible coordinate second jets are included. -/
def coordinatePullbackFirstJet (Q : Matrix I I ℝ) (H : I → I → I → ℝ)
    (J : ConnectionFirstJet I L) : ConnectionFirstJet I L where
  A i := ∑ a, Q a i • J.A a
  D i j := (∑ a, ∑ b, (Q a i * Q b j) • J.D a b) +
    ∑ a, H a i j • J.A a

/-- Curvature transforms tensorially under the residual coordinate
second-jet transformation; the symmetric second-derivative term
cancels, and the bracket transforms with both first-derivative factors. -/
theorem firstJetCurvature_coordinatePullback (Q : Matrix I I ℝ)
    (H : I → I → I → ℝ) (hH : ∀ a i j, H a i j = H a j i)
    (J : ConnectionFirstJet I L) (i j : I) :
    firstJetCurvature (coordinatePullbackFirstJet Q H J) i j =
      ∑ a, ∑ b, (Q a i * Q b j) • firstJetCurvature J a b := by
  have hs : (∑ a, ∑ b, (Q a j * Q b i) • J.D a b) =
      ∑ a, ∑ b, (Q a i * Q b j) • J.D b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  have hsym : (∑ a, H a j i • J.A a) = ∑ a, H a i j • J.A a := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hH a j i]
  have hb : (∑ a, ∑ b, (Q b j * Q a i) • ⁅J.A a,J.A b⁆) =
      ∑ a, ∑ b, (Q a i * Q b j) • ⁅J.A a,J.A b⁆ := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  simp only [firstJetCurvature,coordinatePullbackFirstJet,
    sum_lie_sum,smul_lie,lie_smul,smul_smul,smul_add,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hs,hsym,hb]
  abel

/-- The induced coordinate action on curvature, independent of the
second-derivative part. Its explicit formula is proved below. -/
def formalCoordinateCurvature (Q : Matrix I I ℝ) (F : AlternatingCurvature I L) :
    AlternatingCurvature I L :=
  formalJetCurvature (coordinatePullbackFirstJet Q (fun _ _ _ ↦ 0) (curvatureNormalJet F))

theorem formalCoordinateCurvature_apply (Q : Matrix I I ℝ) (F : AlternatingCurvature I L)
    (i j : I) :
    (formalCoordinateCurvature Q F).val i j =
      ∑ a, ∑ b, (Q a i * Q b j) • F.val a b := by
  change firstJetCurvature (coordinatePullbackFirstJet Q (fun _ _ _ ↦ 0)
    (curvatureNormalJet F)) i j = _
  rw [firstJetCurvature_coordinatePullback Q _ (fun _ _ _ ↦ rfl)]
  have h (a b : I) : firstJetCurvature (curvatureNormalJet F) a b = F.val a b :=
    congrArg (fun K : AlternatingCurvature I L ↦ K.val a b)
      (formalJetCurvature_normalJet F)
  simp_rw [h]

theorem formalJetCurvature_coordinatePullback (Q : Matrix I I ℝ)
    (H : I → I → I → ℝ) (hH : ∀ a i j, H a i j = H a j i)
    (J : ConnectionFirstJet I L) :
    formalJetCurvature (coordinatePullbackFirstJet Q H J) =
      formalCoordinateCurvature Q (formalJetCurvature J) := by
  apply Subtype.ext
  funext i j
  change firstJetCurvature (coordinatePullbackFirstJet Q H J) i j =
    (formalCoordinateCurvature Q (formalJetCurvature J)).val i j
  rw [firstJetCurvature_coordinatePullback Q H hH,formalCoordinateCurvature_apply]
  rfl

/-- Residual constant gauge transformations act by Lie algebra
automorphisms (in particular by the adjoint action). -/
def colorFirstJet (e : L ≃ₗ⁅ℝ⁆ L) (J : ConnectionFirstJet I L) :
    ConnectionFirstJet I L where
  A i := e (J.A i)
  D i j := e (J.D i j)

def colorCurvature (e : L ≃ₗ⁅ℝ⁆ L) (F : AlternatingCurvature I L) :
    AlternatingCurvature I L :=
  ⟨fun i j ↦ e (F.val i j),
    fun i ↦ by
      change e (F.val i i) = 0
      rw [F.property.1 i,map_zero],
    fun i j ↦ by
      change e (F.val j i) = -e (F.val i j)
      rw [F.property.2 i j,map_neg]⟩

omit [Fintype I] in
theorem formalJetCurvature_color (e : L ≃ₗ⁅ℝ⁆ L) (J : ConnectionFirstJet I L) :
    formalJetCurvature (colorFirstJet e J) = colorCurvature e (formalJetCurvature J) := by
  apply Subtype.ext
  funext i j
  change firstJetCurvature (colorFirstJet e J) i j = e (firstJetCurvature J i j)
  simp [firstJetCurvature,colorFirstJet,e.map_lie]

/-- Equivariance descends through the curvature factor for the
supplied residual coordinate and color transformation families.
In particular, the coordinate family can be the invertible
coordinate second jets, and the color family can be the adjoint
automorphisms of the specified gauge group; no equivariance under
singular coordinate maps or unrelated automorphisms is required.
This is the set-level formal-coordinate orbit reduction of KMS
§28.1 and §52.3, not the smooth principal-bundle theorem. -/
theorem firstJetInvariant_equivariant_curvatureFactorization {Coord Color T : Type*}
    (f : ConnectionFirstJet I L → T)
    (hkernel : ∀ u J, f (gaugeFirstJetAct u J) = f J)
    (coordinateFirst : Coord → Matrix I I ℝ)
    (coordinateSecond : Coord → I → I → I → ℝ)
    (coordinateSymmetric : ∀ c a i j,
      coordinateSecond c a i j = coordinateSecond c a j i)
    (colorEquiv : Color → (L ≃ₗ⁅ℝ⁆ L))
    (coordinateAction : Coord → T → T) (colorAction : Color → T → T)
    (hcoord : ∀ c J,
      f (coordinatePullbackFirstJet (coordinateFirst c) (coordinateSecond c) J) =
        coordinateAction c (f J))
    (hcolor : ∀ c J, f (colorFirstJet (colorEquiv c) J) = colorAction c (f J)) :
    ∃! g : AlternatingCurvature I L → T,
      (∀ J, f J = g (formalJetCurvature J)) ∧
      (∀ c F, g (formalCoordinateCurvature (coordinateFirst c) F) =
        coordinateAction c (g F)) ∧
      (∀ c F, g (colorCurvature (colorEquiv c) F) = colorAction c (g F)) := by
  obtain ⟨g,hg,hu⟩ := (firstJetInvariant_iff_unique_curvatureFactorization f).mp hkernel
  refine ⟨g,⟨hg,?_,?_⟩,fun g' h' ↦ hu g' h'.1⟩
  · intro c F
    have h1 := hg (coordinatePullbackFirstJet (coordinateFirst c)
      (coordinateSecond c) (curvatureNormalJet F))
    rw [formalJetCurvature_coordinatePullback _ _ (coordinateSymmetric c),
      formalJetCurvature_normalJet] at h1
    have h2 := hg (curvatureNormalJet F)
    rw [formalJetCurvature_normalJet] at h2
    rw [← h1,hcoord c,h2]
  · intro c F
    have h1 := hg (colorFirstJet (colorEquiv c) (curvatureNormalJet F))
    rw [formalJetCurvature_color,formalJetCurvature_normalJet] at h1
    have h2 := hg (curvatureNormalJet F)
    rw [formalJetCurvature_normalJet] at h2
    rw [← h1,hcolor c,h2]

end Residual

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

end
