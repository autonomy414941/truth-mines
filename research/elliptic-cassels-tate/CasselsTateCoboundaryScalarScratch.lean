import CasselsLocalScalarFiniteDescentScratch
import CasselsNormalEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateCoboundaryScalarScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsTwistedLineCochainScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsGeometricLocalResidualScratch CasselsLocalScalarFiniteDescentScratch
open CasselsNormalEmbeddingComparisonScratch
open scoped Classical WeierstrassCurve.Affine

variable {K F T : Type} [Field K] [Field F] [Field T] [CharZero F] [CharZero T]
variable [Algebra K F] [Algebra K T] [IsGalois K F] [IsGalois K T] [IsAlgClosed T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(F/K)
local notation "H" => Gal(T/K)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- If the second genus-one homogeneous space has a rational point
already at the global stage, the corrected rational class comes
from a single global scalar Brauer class. -/
theorem second_coboundary_global_scalar
    (ν : F →ₐ[K] T) (a b : PointCocycle W (MonoidHom.id G))
    (R : (W.baseChange F).Point)
    (hR : ∀ g, b.toFun g + pointCoeff W g R = R)
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Fˣ)
    (hf : ∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap F (W.baseChange F).FunctionField).toMonoidHom (t g h))) :
    ∃ x : H2 (scalarUnitRep (MonoidHom.id G)),
      ((groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a)) x =
        H2π (twistUnitRep W (MonoidHom.id G) a) f := by
  let r := restrictAlong ν
  have hr (g : H) : ν.comp (r g).toAlgHom = g.toAlgHom.comp ν :=
    AlgHom.ext (restrictAlong_commutes ν g)
  exact exists_scalar_class_of_geometric_cover W (MonoidHom.id G) (MonoidHom.id H)
    r ν hr (restrictAlong_surjective ν) a b R hR f t hf

#print axioms second_coboundary_global_scalar

end CasselsTateCoboundaryScalarScratch
