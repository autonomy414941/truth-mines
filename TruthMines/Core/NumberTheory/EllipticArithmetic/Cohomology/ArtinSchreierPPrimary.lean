/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierTensor
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.PrimaryTorsionVanishing

/-!
# Characteristic-p cohomological dimension

The Artin–Schreier vanishing for modules killed by p extends first to
modules killed by any power of p via the multiplication exact sequences,
then to arbitrary elementwise p-primary torsion modules using compactness
of continuous homogeneous cochains.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (p : ℕ) [Fact p.Prime] [CharP L p] [IsSepClosed L]

local notation "AG" => (L ≃ₐ[K] L)

/-- Vanishing above degree one for discrete modules killed by a power
of the field characteristic. -/
theorem boundedPrimaryGaloisCohomology_succ_succ_subsingleton (r n : ℕ)
    (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (ht : ∀ a : A, (p^r) • a = 0) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) :=
  boundedPrimaryCohomology_succ_subsingleton p (n+1)
    (fun B hB hLC => primeTorsionGaloisCohomology_succ_succ_subsingleton p B hB hLC n)
    r A hA ht

/-- Characteristic-p Galois cohomological dimension at most one, for every
discrete Galois module with elementwise p-primary torsion. -/
theorem primaryGaloisCohomology_succ_succ_subsingleton (A : Rep.{0,0,0} ℤ AG)
    (hA : ∀ a : A, IsLocallyConstant (fun g : AG => A.ρ g a))
    (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0) (n : ℕ) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) :=
  primaryCohomology_succ_subsingleton p (n+1)
    (fun B hB hLC => primeTorsionGaloisCohomology_succ_succ_subsingleton p B hB hLC n)
    A hA ht

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
