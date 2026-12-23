module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Geometric
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints

/-!
# The elliptic Kummer short exact sequence

Use the actual Mathlib continuous H¹ of the Core geometric point action.
The Kummer connecting map and the coefficient inclusion yield
`0 → E(K)/nE(K) → H¹(K,E[n]) → H¹(K,E)[n] → 0` for every positive
integer and elliptic Weierstrass model over a Core number field.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, X.4, sequence (*).
-/


section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TruthMines.Core.NumberTheory.Transcendence
open CategoryTheory groupCohomology Rep
open scoped WeierstrassCurve.Affine

@[expose] public section
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K]

attribute [local instance] qbAlg

/-- Surjectivity of multiplication by a positive integer on the Core geometric module. -/
theorem point_nsmul_surjective (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun P : pointRep W => n • P) := by
  let : (W.toAffine⁄qbar).IsElliptic := inferInstanceAs (W.map (algebraMap K qbar)).IsElliptic
  exact nsmul_surjective_algebraicallyClosed (W.toAffine⁄qbar) n hn

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

/-- The morphism on native continuous H¹ induced by multiplication of
discrete coefficients acts as multiplication on cohomology. -/
private theorem nativeCoeff_multiplication {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Rep ℤ G) (n : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (x : nativeH1 A) :
    nativeCoeffMap (repMultiplication A n) x = n • x := by
  let e := discreteH1Comparison A hA
  apply e.injective
  change e (nativeCoeffMap (repMultiplication A n) x) = e (n • x)
  rw [discreteH1Comparison_natural _ hA hA, map_nsmul]
  apply Subtype.ext
  obtain ⟨z,hz,he⟩ := (mem_continuousClasses_iff A (e x).val).1 (e x).prop
  change groupCohomology.map (MonoidHom.id G) (repMultiplication A n) 1 (e x).val =
    n • (e x).val
  rw [← he,H1π_comp_map_apply,← map_nsmul]
  rfl

abbrev WModule (W : WeierstrassCurve K) := pointRep W
abbrev WTorsion (W : WeierstrassCurve K) (n : ℕ) := repTorsion (WModule W) n

def baseMul (W : WeierstrassCurve K) (n : ℕ) : BasePoints W →ₗ[ℤ] BasePoints W :=
  n • LinearMap.id

def pointH1Mul (W : WeierstrassCurve K) (n : ℕ) :
    nativeH1 (pointRep W) →ₗ[ℤ] nativeH1 (pointRep W) :=
  n • LinearMap.id

/-- The Kummer connecting homomorphism before quotienting by rational multiples. -/
def pointKummerMap (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    BasePoints W →ₗ[ℤ] nativeH1 (WTorsion W n) :=
  (nativeConnecting (multiplicationSequence_shortExact (WModule W) n (point_nsmul_surjective W n hn))
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W))
    (locallyConstant_pointOrbit W)).comp (basePointsEquivInvariants W).toAddMonoidHom.toIntLinearMap

/-- The coefficient inclusion `E[n] ⟶ E` on continuous H¹. -/
abbrev pointTorsionMap (W : WeierstrassCurve K) (n : ℕ) :
    nativeH1 (WTorsion W n) ⟶ nativeH1 (pointRep W) :=
  nativeCoeffMap (multiplicationSequence (WModule W) n).f

private theorem pointKummer_exact (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    Function.Exact (baseMul W n) (pointKummerMap W n hn) ∧
    Function.Exact (pointKummerMap W n hn) (pointTorsionMap W n) ∧
    Function.Exact (pointTorsionMap W n) (pointH1Mul W n) := by
  let S := multiplicationSequence (WModule W) n
  let hS : S.ShortExact :=
    multiplicationSequence_shortExact (WModule W) n (point_nsmul_surjective W n hn)
  let β := basePointsEquivInvariants W
  let d := nativeConnecting hS
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W))
    (locallyConstant_pointOrbit W)
  obtain ⟨h0,h1,h2⟩ := nativeConnecting_exact hS
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W))
    (locallyConstant_pointOrbit W) (locallyConstant_pointOrbit W)
  have hb (P : BasePoints W) : (invariantsFunctor ℤ (GK K)).map S.g (β P) = β (baseMul W n P) := by
    rw [show baseMul W n P = n • P from rfl, map_nsmul]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro P
    change d (β P) = 0 ↔ ∃ Q, baseMul W n Q = P
    constructor
    · intro hP
      obtain ⟨Q,hQ⟩ := (h0 (β P)).1 hP
      obtain ⟨Q',rfl⟩ := β.surjective Q
      exact ⟨Q',β.injective ((hb Q').symm.trans hQ)⟩
    · rintro ⟨Q,rfl⟩
      exact (h0 _).2 ⟨β Q,hb Q⟩
  · intro z
    change _ ↔ ∃ Q, d (β Q) = z
    constructor
    · intro hz
      obtain ⟨Q,hQ⟩ := (h1 z).1 hz
      obtain ⟨Q',rfl⟩ := β.surjective Q
      exact ⟨Q',hQ⟩
    · rintro ⟨Q,rfl⟩
      exact (h1 _).2 ⟨β Q,rfl⟩
  · intro z
    have hNM : nativeCoeffMap S.g z = pointH1Mul W n z :=
      nativeCoeff_multiplication (WModule W) n (locallyConstant_pointOrbit W) z
    rw [← hNM]
    exact h2 z

/-- The standard rational point quotient `E(K)/nE(K)`. -/
abbrev KummerQuotient (W : WeierstrassCurve K) (n : ℕ) :=
  BasePoints W ⧸ LinearMap.range (baseMul W n)

/-- The actual `n`-torsion subgroup of Mathlib's continuous point cohomology. -/
abbrev KummerTarget (W : WeierstrassCurve K) (n : ℕ) :=
  (LinearMap.ker (pointH1Mul W n)).toAddSubgroup

private theorem pointKummer_ker (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    LinearMap.ker (pointKummerMap W n hn) = LinearMap.range (baseMul W n) :=
  LinearMap.exact_iff.1 (pointKummer_exact W n hn).1

/-- The canonical Kummer map from the rational point quotient. -/
def pointKummerInjection (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    KummerQuotient W n →ₗ[ℤ] nativeH1 (WTorsion W n) :=
  (LinearMap.range (baseMul W n)).liftQ (pointKummerMap W n hn)
    (by exact (pointKummer_ker W n hn).ge)

/-- The map to the killed-by-`n` subgroup of point cohomology. -/
def pointKummerProjection (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    nativeH1 (WTorsion W n) →+ KummerTarget W n :=
  (pointTorsionMap W n).hom.toLinearMap.toAddMonoidHom.codRestrict _ (by
    intro z
    exact ((pointKummer_exact W n hn).2.2 _).2 ⟨z,rfl⟩)

/-- The Kummer short exact sequence for every elliptic Weierstrass equation over
a number field and every positive integer, on Mathlib's actual continuous
cohomology with discrete geometric point coefficients. -/
theorem pointKummer_shortExact (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (pointKummerInjection W n hn) ∧
    Function.Exact (pointKummerInjection W n hn) (pointKummerProjection W n hn) ∧
    Function.Surjective (pointKummerProjection W n hn) := by
  have H := pointKummer_exact W n hn
  refine ⟨?_,?_,?_⟩
  · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ (pointKummer_ker W n hn).symm)
  · intro z
    constructor
    · intro hz
      obtain ⟨P,hP⟩ := (H.2.1 z).1 (congrArg Subtype.val hz)
      exact ⟨Submodule.Quotient.mk P,hP⟩
    · rintro ⟨Q,rfl⟩
      obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ Q
      apply Subtype.ext
      exact (H.2.1 _).2 ⟨P,rfl⟩
  · intro z
    obtain ⟨y,hy⟩ := (H.2.2 z.val).1 z.prop
    exact ⟨y,Subtype.ext hy⟩


end
end
end TruthMines.Core.NumberTheory.EllipticArithmetic

end
