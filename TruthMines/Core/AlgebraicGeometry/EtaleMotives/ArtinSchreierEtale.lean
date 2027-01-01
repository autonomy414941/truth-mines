/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldEtaleContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierPPrimary

/-!
# Characteristic-p étale cohomological dimension

For every field of characteristic p, the actual small étale cohomology of
a sheaf with discrete p-primary torsion geometric Galois stalk vanishes
in every degree above one.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

variable (p : ℕ) [Fact p.Prime] (K Ω : Type)
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω

/-- The p-cohomological dimension of a characteristic-p field is at most
one: here the coefficient is an actual abelian sheaf on the small étale
site, with elementwise p-primary torsion geometric Galois stalk. -/
theorem fieldEtalePPrimaryH_succ_succ_subsingleton
    (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{0})
    (ht : ∀ a : ((E).functor.obj F).obj, ∃ r : ℕ, (p^r) • a = 0) (n : ℕ) :
    Subsingleton (etaleH X₀ F (n+2)) := by
  letI : CharP Ω p := charP_of_injective_algebraMap' K p
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  let M := (E).functor.obj F
  letI := primaryGaloisCohomology_succ_succ_subsingleton (K := K) (L := Ω) p
    M.obj M.property ht n
  exact (fieldEtaleContinuousCohomologyEquiv K Ω F (n+2)).injective.subsingleton

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
