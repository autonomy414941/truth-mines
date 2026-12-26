/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.CategoryTheory.SpectralObjectRectangle
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousHochschildSerre
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.SpectralObject
open TruthMines.Core.CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TopRep

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section ExtensionBounds
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
  (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]

local instance subgroupCompact : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
set_option backward.isDefEq.respectTransparency false

/-- Elementwise primary torsion of the genuine cohomology in every degree:
a representative locally constant cocycle has finite image. -/
theorem continuousCohomology_primary {J : Type} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [CompactSpace J] [T2Space J]
    (A : Rep.{0,0,0} ℤ J) (p n : ℕ) (ht : ∀ a : A, ∃ r : ℕ, (p^r) • a = 0)
    (x : continuousCohomology n (discreteTopRep A)) : ∃ r : ℕ, (p^r) • x = 0 := by
  classical
  let C := equivariantTupleComplex A J
  let e := nativeContinuousTupleCohomologyEquiv A n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1
    (inferInstance : Epi (C.homologyπ n)) (e x)
  let c := C.iCycles n z
  have hf := c.prop.1.range_finite
  choose r hr using ht
  let R := hf.toFinset.sup r
  have hc : (p^R) • c = 0 := by
    apply Subtype.ext
    funext v
    change (p^R) • c.val v = 0
    have hle : r (c.val v) ≤ R := Finset.le_sup (f := r) (hf.mem_toFinset.mpr ⟨v,rfl⟩)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk,pow_add,mul_nsmul]
    have h : (p^r (c.val v)) • c.val v = 0 := hr _
    rw [h,nsmul_zero]
  have hz0 : (p^R) • z = 0 := by
    apply (ModuleCat.mono_iff_injective (C.iCycles n)).1
      (inferInstance : Mono (C.iCycles n))
    rw [map_nsmul, map_zero]
    exact hc
  refine ⟨R, e.injective ?_⟩
  rw [map_nsmul,map_zero,← hz,← map_nsmul,hz0,map_zero]

theorem hsOutsideRectangle (p m n : ℕ)
    (hNdim : HasPCohomologicalDimensionLE p N n)
    (hQdim : HasPCohomologicalDimensionLE p (G ⧸ N) m)
    (A : DiscreteContinuousRep G) (ht : ∀ a : A.obj, ∃ r : ℕ, (p^r) • a = 0)
    (i j : ℕ) (hij : m < i ∨ n < j) :
    IsZero (((continuousHochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page 2).X (i,j)) := by
  let B := continuousNormalSubgroupCohomologyRep N A j
  let D := (discreteContinuousSubgroupRestrict N).obj A
  have htD : ∀ a : D.obj, ∃ r : ℕ, (p^r) • a = 0 := ht
  have htB (x : B.obj) : ∃ r : ℕ, (p^r) • x = 0 := continuousCohomology_primary D.obj p j htD x
  apply IsZero.of_iso (Y := ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
    (continuousCohomology i (discreteTopRep B.obj))))
    _ (continuousHochschildSerreE₂Iso N A i j)
  apply (ModuleCat.isZero_iff_subsingleton).2
  rcases hij with hi | hj
  · exact hQdim B.obj B.property htB i hi
  · have hzero : Subsingleton B.obj := hNdim D.obj D.property htD j hj
    have hz (x : continuousCohomology i (discreteTopRep B.obj)) : x = 0 := by
      have he := continuousCohomology_nsmul_eq_zero_of_coeff B.obj 1 i
        (fun b => hzero.elim _ _) x
      simpa using he
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- NSW III.3.3.8, general ordinary dimension inequality for every
actual extension by a closed normal subgroup of a profinite group. -/
theorem extensionDimensionLE (p m n : ℕ) [Fact p.Prime]
    (hNdim : HasPCohomologicalDimensionLE p N n)
    (hQdim : HasPCohomologicalDimensionLE p (G ⧸ N) m) :
    HasPCohomologicalDimensionLE p G (m+n) := by
  intro B hB ht q hq
  let A : DiscreteContinuousRep G := ⟨B,hB⟩
  have hz := rectangleAbutmentZero (continuousHochschildSerreSpectralObject N A) m n q hq
    (hsOutsideRectangle N p m n hNdim hQdim A ht)
  apply (ModuleCat.isZero_iff_subsingleton).1
  exact hz.of_iso (continuousHochschildSerreAbutmentIso N A q).symm

/-- The actual HSS corner at the sum of two ordinary dimension bounds,
for arbitrary elementwise p-primary torsion coefficients. -/
def topExtensionCohomologyIso (p m n : ℕ)
    (hNdim : HasPCohomologicalDimensionLE p N n)
    (hQdim : HasPCohomologicalDimensionLE p (G ⧸ N) m)
    (A : DiscreteContinuousRep G) (ht : ∀ a : A.obj, ∃ r : ℕ, (p^r) • a = 0) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology m (discreteTopRep (continuousNormalSubgroupCohomologyRep N A n).obj)) ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology (m+n) (discreteTopRep A.obj)) :=
  (continuousHochschildSerreE₂Iso N A m n).symm ≪≫
  rectangleCornerAbutmentIso (continuousHochschildSerreSpectralObject N A) m n
    (hsOutsideRectangle N p m n hNdim hQdim A ht) ≪≫
  eqToIso (congrArg (spectralAbutment (continuousHochschildSerreSpectralObject N A))
    (by omega : (m:ℤ)+(n:ℤ) = ((m+n:ℕ):ℤ))) ≪≫
  continuousHochschildSerreAbutmentIso N A (m+n)

end ExtensionBounds

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
