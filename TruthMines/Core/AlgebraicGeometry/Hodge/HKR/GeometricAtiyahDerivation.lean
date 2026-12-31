module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahJetSections
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahSquareZero
public import Mathlib.RingTheory.Derivation.ToSquareZero

/-! # The genuine relative universal jet derivation on opens of the source
Construct the derivation as the difference of the two geometric lifts using
the square-zero ideal theorem, not by declaring the affine Kähler coordinate
isomorphisms to glue.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

private theorem diagonal_snd_preimage (V : X.Opens) :
    pullback.diagonal f ⁻¹ᵁ ((pullback.snd f f) ⁻¹ᵁ V) = V := by
  ext x
  have h := congrArg (fun t : X ⟶ X => t x) (pullback.diagonal_snd f)
  change pullback.snd f f (pullback.diagonal f x) = x at h
  exact iff_of_eq (congrArg (fun z : X => z ∈ V) h)

/-- The ideal of sections vanishing on the diagonal is square-zero, over
every open of the source. -/
theorem jetReduction_kernel_square (V : X.Opens) :
    RingHom.ker (jetReduction f V).hom ^ 2 = ⊥ := by
  let W := pullback.snd f f ⁻¹ᵁ V
  let h := diagonal_snd_preimage f V
  let g := X.presheaf.map (eqToHom h.symm).op
  have hc : ambientJetReduction f W ≫ g = jetReduction f V := by
    simp only [g, ambientJetReduction, jetReduction, Scheme.Hom.appLE_map]
    rfl
  have hk (x : jetsOver f V) (hx : x ∈ RingHom.ker (jetReduction f V).hom) :
      ambientJetReduction f W x = 0 := by
    apply (ConcreteCategory.bijective_of_isIso g).1
    rw [map_zero]
    exact (ConcreteCategory.congr_hom hc x).trans hx
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  exact ambientJetKernel_mul_eq_zero_on_open f W a b (hk a ha) (hk b hb)

/-- The two ring maps are equal on the base, since the two projections
of the fiber product have the same composite to the base scheme. -/
theorem jetEndpoints_on_ground (V : X.Opens) :
    f.appLE ⊤ V (by simp) ≫ leftScalars f V = f.appLE ⊤ V (by simp) ≫ rightScalars f V := by
  rw [leftScalars, rightScalars, (firstJetRight f).app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have h : firstJetLeft f ≫ f = firstJetRight f ≫ f := by
    simp only [firstJetLeft, firstJetRight, Category.assoc, pullback.condition]
  have congr_app {T : Scheme.{u}} (a b : T ⟶ S) (hab : a = b) (W : T.Opens)
      (ha : W ≤ a ⁻¹ᵁ ⊤) (hb : W ≤ b ⁻¹ᵁ ⊤) :
      a.appLE ⊤ W ha = b.appLE ⊤ W hb := by subst b; rfl
  exact congr_app _ _ h _ _ _

/-- The coefficient module is the augmentation ideal with the right endpoint
action. It is not the quotient algebra with an implicitly chosen left action. -/
abbrev jetGround (V : X.Opens) : Algebra Γ(S, ⊤) Γ(X, V) :=
  (f.appLE ⊤ V (by simp)).hom.toAlgebra
abbrev jetRightAlgebra (V : X.Opens) : Algebra Γ(X, V) (jetsOver f V) :=
  (rightScalars f V).hom.toAlgebra
abbrev jetGroundAlgebra (V : X.Opens) : Algebra Γ(S, ⊤) (jetsOver f V) :=
  ((f.appLE ⊤ V (by simp)) ≫ rightScalars f V).hom.toAlgebra
abbrev jetGroundTower (V : X.Opens) :
    letI := jetGround f V
    letI := jetRightAlgebra f V
    letI := jetGroundAlgebra f V
    IsScalarTower Γ(S, ⊤) Γ(X, V) (jetsOver f V) := by
  letI := jetGround f V
  letI := jetRightAlgebra f V
  letI := jetGroundAlgebra f V
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- The canonical geometric relative derivation, using the existing
square-zero lift correspondence on the two actual section maps. -/
def jetDerivation (V : X.Opens) :
    letI := jetGround f V
    letI := jetRightAlgebra f V
    letI := jetGroundAlgebra f V
    letI := jetGroundTower f V
    Derivation Γ(S, ⊤) Γ(X, V) (RingHom.ker (jetReduction f V).hom) := by
  letI := jetGround f V
  letI := jetRightAlgebra f V
  letI := jetGroundAlgebra f V
  letI := jetGroundTower f V
  let L : Γ(X, V) →ₐ[Γ(S, ⊤)] jetsOver f V :=
    { (leftScalars f V).hom with commutes' := fun r =>
        ConcreteCategory.congr_hom (jetEndpoints_on_ground f V) r }
  let I := RingHom.ker (jetReduction f V).hom
  refine derivationToSquareZeroOfLift I (jetReduction_kernel_square f V) L ?_
  ext a
  change Ideal.Quotient.mk I (leftScalars f V a) = Ideal.Quotient.mk I (rightScalars f V a)
  exact Ideal.Quotient.eq.mpr (geometricDifference f V a).2

/-- The derivation carries a section to the difference of the left and right
lifts in the actual augmentation ideal. -/
theorem jetDerivation_apply (V : X.Opens) (a : Γ(X, V)) :
    letI := jetGround f V
    letI := jetRightAlgebra f V
    letI := jetGroundAlgebra f V
    letI := jetGroundTower f V
    jetDerivation f V a = geometricDifference f V a := rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
