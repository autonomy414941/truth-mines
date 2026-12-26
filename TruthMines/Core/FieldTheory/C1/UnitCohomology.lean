module

public import TruthMines.Core.FieldTheory.C1.CohomologicalDimension
public import TruthMines.Core.NumberTheory.PadicHodge.GaloisHilbert90
public import TruthMines.Core.Algebra.BrauerGroup.NativeUnitCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.StrictCohomologicalDimension

/-!
# Cohomology of the multiplicative group over a C1 field

For any C1 field, native continuous cohomology of the units of its
separable closure vanishes in every positive degree. Degrees one and two
are Hilbert 90 and the Brauer comparison, respectively; higher degrees
use the all-prime cohomological dimension bound and the strict dimension
argument. This is the Galois-cohomological assertion used in Stacks Project
Proposition 59.67.4 (tag 03R8), applied to C1 fields.
-/

@[expose] public section
open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.FieldTheory.C1
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Core.FieldTheory.C1
variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]

theorem nativeUnitCohomology_subsingleton_of_C1 (hK : IsC1Field K) (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.ofAlgebraAutOnUnits K L))) := by
  rcases n with _|n
  · exact ⟨fun x y => (nativeH1_units_eq_zero x).trans (nativeH1_units_eq_zero y).symm⟩
  rcases n with _|n
  · exact (nativeUnitH2_subsingleton_iff_brauer K L).2
      (brauerGroup_subsingleton_of_isC1Field hK)
  have hcd (p : ℕ) (hp : p.Prime) : HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 := by
    letI : Fact p.Prime := ⟨hp⟩
    exact hasPCohomologicalDimensionLE_of_isC1Field K L p hK
  exact highNativeCohomology_subsingleton 1 hcd
    (Rep.ofAlgebraAutOnUnits K L) units_rep_orbit_locallyConstant (n+2) (by omega)

end TruthMines.Core.FieldTheory.C1
