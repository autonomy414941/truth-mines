/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The open subgroup inherits the existing topological subgroup structure. -/
instance openSubgroupIsTopologicalGroup (S : OpenSubgroup G) :
    IsTopologicalGroup S := inferInstanceAs (IsTopologicalGroup S.toSubgroup)

/-- Local compactness passes to the open subgroup via its open embedding. -/
instance openSubgroupLocallyCompactSpace [LocallyCompactSpace G] (S : OpenSubgroup G) :
    LocallyCompactSpace S := S.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace

/-- Every open subgroup of a compact topological group is compact. -/
instance openSubgroupCompactSpace [CompactSpace G] (S : OpenSubgroup G) :
    CompactSpace S := isCompact_iff_compactSpace.mp S.isClosed.isCompact

/-- Right cosets represented by the native left coset quotient via inversion. -/
abbrev rightCosetProjection (S : OpenSubgroup G) (x : G) : G ⧸ S.toSubgroup :=
  QuotientGroup.mk x⁻¹

omit [IsTopologicalGroup G] in
theorem rightCosetProjection_eq_iff (S : OpenSubgroup G) (x y : G) :
    rightCosetProjection S x = rightCosetProjection S y ↔ x*y⁻¹ ∈ S := by
  rw [QuotientGroup.eq]
  simp

omit [IsTopologicalGroup G] in
@[simp] theorem rightCosetProjection_mul (S : OpenSubgroup G) (s : S) (x : G) :
    rightCosetProjection S ((s : G)*x) = rightCosetProjection S x :=
  (rightCosetProjection_eq_iff S _ _).mpr (by simp [mul_assoc])

theorem rightCosetProjection_continuous (S : OpenSubgroup G) :
    Continuous (rightCosetProjection S) :=
  QuotientGroup.continuous_mk.comp continuous_inv

omit [IsTopologicalGroup G] in
theorem rightCosetProjection_surjective (S : OpenSubgroup G) :
    Function.Surjective (rightCosetProjection S) := by
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g⁻¹,by simp [rightCosetProjection]⟩

/-- A normalized transversal, viewed as a map from the discrete quotient. -/
def rightCosetSection (S : OpenSubgroup G) (q : G ⧸ S.toSubgroup) : G := by
  classical
  exact if q = rightCosetProjection S 1 then 1 else
    (rightCosetProjection_surjective S q).choose

omit [IsTopologicalGroup G] in
@[simp] theorem rightCosetSection_one (S : OpenSubgroup G) :
    rightCosetSection S (rightCosetProjection S 1) = 1 := by
  unfold rightCosetSection
  simp

omit [IsTopologicalGroup G] in
@[simp] theorem rightCosetProjection_section (S : OpenSubgroup G) (q : G ⧸ S.toSubgroup) :
    rightCosetProjection S (rightCosetSection S q) = q := by
  unfold rightCosetSection
  split_ifs with h
  · exact h.symm
  · exact (rightCosetProjection_surjective S q).choose_spec

theorem rightCosetSection_continuous (S : OpenSubgroup G) :
    Continuous (rightCosetSection S) := continuous_of_discreteTopology

/-- The genuine continuous equivariant retraction onto an open subgroup. -/
def openSubgroupRetract (S : OpenSubgroup G) (x : G) : S :=
  ⟨x * (rightCosetSection S (rightCosetProjection S x))⁻¹,
    (rightCosetProjection_eq_iff S _ _).mp (rightCosetProjection_section S _).symm⟩

omit [IsTopologicalGroup G] in
@[simp] theorem openSubgroupRetract_mul (S : OpenSubgroup G) (s : S) (x : G) :
    openSubgroupRetract S ((s : G)*x) = s * openSubgroupRetract S x := by
  apply Subtype.ext
  change ((s : G)*x) * (rightCosetSection S (rightCosetProjection S ((s : G)*x)))⁻¹ =
    (s : G)*(x * (rightCosetSection S (rightCosetProjection S x))⁻¹)
  rw [rightCosetProjection_mul, mul_assoc]

omit [IsTopologicalGroup G] in
@[simp] theorem openSubgroupRetract_subtype (S : OpenSubgroup G) (s : S) :
    openSubgroupRetract S (s : G) = s := by
  have h : rightCosetProjection S (s : G) = rightCosetProjection S 1 :=
    (rightCosetProjection_eq_iff S _ _).mpr (by simp)
  apply Subtype.ext
  change (s : G) * (rightCosetSection S (rightCosetProjection S (s : G)))⁻¹ = (s : G)
  rw [h,rightCosetSection_one,inv_one,mul_one]

omit [IsTopologicalGroup G] in
@[simp] theorem openSubgroupRetract_decompose (S : OpenSubgroup G) (x : G) :
    (openSubgroupRetract S x : G) * rightCosetSection S (rightCosetProjection S x) = x := by
  change (x * _) * _ = x
  simp [mul_assoc]

theorem openSubgroupRetract_continuous (S : OpenSubgroup G) :
    Continuous (openSubgroupRetract S) :=
  (continuous_id.mul ((rightCosetSection_continuous S).comp
    (rightCosetProjection_continuous S)).inv).subtype_mk _

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
