/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousGroupEquivalence

/-!
# Functoriality of p-cohomological dimension

The native upper bound is preserved by topological group isomorphisms
and inherited by open subgroups, by genuine continuous restriction and
Shapiro. Prime-torsion reduction avoids a bounded-exponent hypothesis
on arbitrary coinduced primary torsion modules.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Topological group equivalence preserves the actual p-cohomological
dimension bound, by restriction of the actual discrete coefficients. -/
theorem hasPCohomologicalDimensionLE_of_equiv (p n : ℕ)
    (e : G ≃ₜ* H) (h : HasPCohomologicalDimensionLE p G n) :
    HasPCohomologicalDimensionLE p H n := by
  intro A hA ht q hq
  let B := Rep.res e.toMulEquiv.toMonoidHom A
  have hB (b : B) : IsLocallyConstant (fun g : G => B.ρ g b) :=
    (hA b).comp_continuous e.continuous_toFun
  have hz := h B hB ht q hq
  let E := continuousGroupRestrictEquiv e (discreteTopRep A) q
  exact ⟨fun x y => E.injective (hz.elim _ _)⟩

variable [CompactSpace G] [T2Space G]

/-- The standard bound on the p-cohomological dimension of an open
subgroup, using native Shapiro with the actual coinduced module. -/
theorem hasPCohomologicalDimensionLE_openSubgroup (p n : ℕ) [Fact p.Prime]
    (h : HasPCohomologicalDimensionLE p G n) (S : OpenSubgroup G) :
    HasPCohomologicalDimensionLE p S n := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  apply hasPCohomologicalDimensionLE_of_primeTorsion p n
  intro A hA ht
  let B := openCoinduced S A
  have hB := openCoinduced_orbit_locallyConstant S A hA
  have htB (b : B) : ∃ r : ℕ, (p^r) • b = 0 := by
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Subtype.ext
    funext g
    exact ht (b.val g)
  have hz := h B hB htB (n+1) (Nat.lt_succ_self _)
  let E := continuousShapiroEquiv S A (n+1)
  exact ⟨fun x y => E.symm.injective (hz.elim _ _)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
