/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.FiniteMomentSum
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Int.Interval

/-! # Finite total Segre class in the direct sum of integer Chow groups

Dimension-p terms outside the finite union of [0,dim η] vanish: at
negative p the Chow group itself vanishes; at nonnegative p no source
component can contribute. This is not an element of a completion of A_*. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped DirectSum
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
private theorem noNegativeChow (p : ℤ) (hp : p < 0) :
    Subsingleton (fieldChow s p) := by
  let := noetherianOverField s
  have hd (a : degreeCycles (.ofField s) p) : a = 0 := by
    apply Subtype.ext
    ext x
    by_contra hx
    have e := (mem_degreeCycles _ _ _).mp a.property x hx
    change ((pointTranscendenceDegree s x).toNat : ℤ) = p at e
    omega
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  exact congrArg (QuotientAddGroup.mk' _) ((hd a).trans (hd b).symm)

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) {K : Type u} [Field K]
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sZ" => I.subschemeι ≫ s
local notation "π" => exceptionalToOldCenter I
def segreDegrees : Finset ℤ := by
  classical
  letI := noetherianOverField s
  letI := completionProper I
  exact (componentDegrees (π ≫ sZ)).biUnion (fun d ↦ Finset.Icc 0 d)

private theorem segre_zero_outside (p : ℤ) (hp : p ∉ segreDegrees I s) :
    geometricSegreClass I s p = 0 := by
  let := noetherianOverField s
  let := completionProper I
  by_cases hn : p < 0
  · exact (noNegativeChow sZ p hn).elim _ _
  have he : relevantPowers (π ≫ sZ) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hp
    apply Finset.mem_biUnion.mpr
    exact ⟨p+i,(mem_relevantPowers (π ≫ sZ) p i).mp hi,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  rw [geometricSegreClass,he,Finset.sum_empty]

/-- The geometric Segre class in the ordinary (not completed) homological
Chow group. Every term is defined by the actual nonreduced cone. -/
def segreClass : ⨁ p : ℤ, fieldChow sZ p :=
  DFinsupp.mk (segreDegrees I s) (fun p ↦ geometricSegreClass I s p.val)

theorem segreClass_component (p : ℤ) : segreClass I s p = geometricSegreClass I s p := by
  unfold segreClass
  by_cases he : p ∈ segreDegrees I s
  · exact DFinsupp.mk_of_mem (β := fun p : ℤ ↦ fieldChow sZ p) he
  · exact (DFinsupp.mk_of_notMem (β := fun p : ℤ ↦ fieldChow sZ p) he).trans (segre_zero_outside I s p he).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
