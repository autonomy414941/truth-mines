/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.RationalConstants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! The standard rational-circle sequence gives the actual connecting
isomorphism Hⁿ(G,Q/Z) ≃ Hⁿ⁺¹(G,Z) for profinite groups and n>0. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

abbrev IntRing0 := ULift.{0} ℤ

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
local instance : TopologicalSpace (ULift.{0} ℤ) := ⊥
local instance : DiscreteTopology (ULift.{0} ℤ) := ⟨rfl⟩
local notation "IZ" => (Rep.trivial IntRing0 G ℤ)
local notation "QQ" => (Rep.trivial IntRing0 G ℚ)
local notation "QZ" => (Rep.trivial IntRing0 G (AddCircle (1:ℚ)))

/-- The usual inclusion from the integers to the rationals, as a
morphism of actual trivial representations. -/
def integerRationalInclusion : IZ ⟶ QQ :=
  Rep.ofHom {
    toLinearMap := {
      toFun := Int.cast
      map_add' := Int.cast_add
      map_smul' r a := by change (↑(r.down * a) : ℚ) = _; simp }
    isIntertwining' := fun _ => rfl }

/-- The ordinary quotient from the rationals to Q/Z. -/
def rationalCircleProjection : QQ ⟶ QZ :=
  Rep.ofHom {
    toLinearMap := {
      toFun := fun x : ℚ => (x : AddCircle (1:ℚ))
      map_add' := AddCircle.coe_add _
      map_smul' r a := AddCircle.coe_zsmul _ }
    isIntertwining' := fun _ => rfl }

private theorem rationalCircle_exact :
    Function.Exact (integerRationalInclusion G).hom (rationalCircleProjection G).hom := by
  intro a
  change (a : AddCircle (1:ℚ)) = 0 ↔ ∃ b : ℤ, (b : ℚ) = a
  simpa only [AddCircle.coe_eq_zero_iff, zsmul_one]

/-- The actual short exact sequence of constant representations. -/
def integerCircleSequence : ShortComplex (Rep.{0,0,0} IntRing0 G) :=
  ShortComplex.mk (integerRationalInclusion G) (rationalCircleProjection G) (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    exact (rationalCircle_exact G _).2 ⟨a,rfl⟩)

theorem integerCircleSequence_shortExact : (integerCircleSequence G).ShortExact := by
  let S := integerCircleSequence G
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep IntRing0 G) (ModuleCat IntRing0)).reflects_exact_of_faithful S ?_) ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (rationalCircle_exact G)
  · apply (Rep.mono_iff_injective _).2
    exact (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
  · apply (Rep.epi_iff_surjective _).2
    intro x
    exact Quotient.exists_rep x

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The genuine connecting map for the integer-rational-circle short
exact sequence is invertible in all positive source degrees. -/
def integerCircleConnectingEquiv (n : ℕ) :
    (continuousCohomology (n+1) (discreteTopRep QZ)) ≃+
      (continuousCohomology (n+2) (discreteTopRep IZ)) := by
  let hS := integerCircleSequence_shortExact G
  let hB : ∀ b : (integerCircleSequence G).X₂,
      IsLocallyConstant (fun g => (integerCircleSequence G).X₂.ρ g b) :=
    fun _ => IsLocallyConstant.const _
  let e := nativeContinuousConnecting hS hB (n+1)
  have he := nativeContinuousLongExact hS hB (n+1)
  have h₁ := continuousRationalCohomology_vanish (G := G) n
  have h₂ := continuousRationalCohomology_vanish (G := G) (n+1)
  refine AddEquiv.ofBijective e.toAddMonoidHom ⟨?_,?_⟩
  · apply (AddMonoidHom.ker_eq_bot_iff _).1
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨y,hy⟩ := (he.2.1 x).1 hx
    rw [h₁.elim y 0, map_zero] at hy
    exact hy.symm
  · intro y
    exact (he.2.2 y).1 (h₂.elim _ _)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
