module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicCohomologyFunctor

/-!
# Change of topological coefficients

A continuous ring homomorphism acts on the actual sheaf of continuous
coefficient functions by postcomposition. It gives a semilinear map on
cohomology, natural for all scheme morphisms. The inclusion of the adic
integers in the adic field therefore gives the integral-to-rational map.
No assertion that this map realizes localization of cohomology is needed.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian
open _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S]
variable (c : R →+* S) (hc : Continuous c)
variable {X Y : Scheme.{u}}

/-- Postcomposition on the actual continuous-function coefficient sheaves. -/
def coefficientChange (X : Scheme.{u}) : adicCoeff R X ⟶ adicCoeff S X :=
  ⟨{
    app U := by
      change AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, R)) ⟶
        AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, S))
      exact AddCommGrpCat.ofHom
        { toFun := fun a => ⟨(⟨c, hc⟩ : C(R,S)).comp a.down⟩
          map_zero' := by
            apply ULift.ext
            ext a
            exact map_zero c
          map_add' := by
            intro a b
            apply ULift.ext
            ext x
            exact map_add c _ _ }
    naturality := by
      intro U V h
      ext a
      rfl
  }⟩

lemma coefficientChange_scalar (X : Scheme.{u}) (r : R) :
    coefficientScalar R X r ≫ coefficientChange c hc X =
      coefficientChange c hc X ≫ coefficientScalar S X (c r) := by
  ext U x
  change ULift.{u+1} C(U.unop.left, R) at x
  apply ULift.ext
  apply ContinuousMap.ext
  intro a
  change c (r * x.down a) = c r * c (x.down a)
  exact map_mul c _ _

lemma coefficientToPush_change (f : X ⟶ Y) :
    coefficientChange c hc Y ≫ coefficientToPush S f =
      coefficientToPush R f ≫ (pushImage f).map (coefficientChange c hc X) := by
  ext U a
  rfl

lemma coefficientForward_change (f : X ⟶ Y) :
    (invImage f).map (coefficientChange c hc Y) ≫ coefficientForward S f =
      coefficientForward R f ≫ coefficientChange c hc X := by
  apply ((invAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [coefficientForward, transpose, Equiv.apply_symm_apply]
  exact coefficientToPush_change c hc f

/-- Semilinear change of topological coefficients in each cohomological degree. -/
def cohomChange (X : Scheme.{u}) (n : ℕ) :
    CoeffCohomology R X n →ₛₗ[c] CoeffCohomology S X n where
  __ := Sheaf.H.map (coefficientChange c hc X) n
  map_smul' r x := by
    change Sheaf.H.map (coefficientChange c hc X) n
      (Sheaf.H.map (coefficientScalar R X r) n x) =
        Sheaf.H.map (coefficientScalar S X (c r)) n
          (Sheaf.H.map (coefficientChange c hc X) n x)
    rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, coefficientChange_scalar]

/-- The natural change-of-coefficients map commutes with every scheme pullback,
not just with scheme isomorphisms. -/
lemma cohomChange_natural (f : X ⟶ Y) (n : ℕ) (x : CoeffCohomology R Y n) :
    cohomChange c hc X n (cohomPullback R f n x) =
      cohomPullback S f n (cohomChange c hc Y n x) := by
  rw [cohomPullback_apply, cohomPullback_apply]
  change (extMapEndpoints (invImage f) (constantBack f) (coefficientForward R f) n x).comp
      (Ext.mk₀ (coefficientChange c hc X)) (add_zero n) =
    extMapEndpoints (invImage f) (constantBack f) (coefficientForward S f) n
      (x.comp (Ext.mk₀ (coefficientChange c hc Y)) (add_zero n))
  exact (extMapEndpoints_change (invImage f) (constantBack f)
    (coefficientForward R f) (coefficientForward S f)
    (coefficientChange c hc Y) (coefficientChange c hc X)
    (coefficientForward_change c hc f) x).symm

variable (l : ℕ) [Fact l.Prime]

lemma continuousPadicAlgebraMap : Continuous (algebraMap ℤ_[l] ℚ_[l]) := by
  change Continuous (fun x : ℤ_[l] => (x : ℚ_[l]))
  exact continuous_subtype_val

/-- Native change from integral to rational adic cohomology. -/
abbrev integralToRational (X : Scheme.{u}) (n : ℕ) :
    X.EllAdicCohomology l n →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] RationalEllAdicCohomology X l n :=
  cohomChange (algebraMap ℤ_[l] ℚ_[l]) (continuousPadicAlgebraMap l) X n

lemma integralToRational_natural (f : X ⟶ Y) (n : ℕ) (x : Y.EllAdicCohomology l n) :
    integralToRational l X n (ellAdicPullback l f n x) =
      cohomPullback ℚ_[l] f n (integralToRational l Y n x) :=
  cohomChange_natural (algebraMap ℤ_[l] ℚ_[l]) (continuousPadicAlgebraMap l) f n x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
