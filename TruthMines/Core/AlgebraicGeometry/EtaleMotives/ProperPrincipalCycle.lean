/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperDivisorNeighborhood
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalDivisor

/-! # Proper pushforward of a principal cycle in equal dimension
We use the pinned cycle map with its intrinsic dimension filter. No
hypothesis comparing local multiplicities or residue degrees is required. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

universe u
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The codimension-one criterion in terms of any integral dimension function
on a scheme with a generic point. No assumption of equidimensionality is used. -/
theorem coheight_one_of_dimension_step [IsIntegral Y]
    (ε : CycleDimensionFunction Y) {y : Y} (h : ε.dim (genericPoint Y) = ε.dim y + 1) :
    coheight y = 1 := by
  have ht (z : Y) : z ≤ genericPoint Y := (genericPoint_spec Y).specializes (Set.mem_univ z)
  have hm : IsMax (genericPoint Y) := fun z _ ↦ ht z
  have hmono {a b : Y} (hab : a ≤ b) : ε.dim a ≤ ε.dim b := by
    by_cases hba : b ≤ a
    · have e : a = b := (Specializes.antisymm hba hab).eq
      rw [e]
    · exact (ε.strictMono (lt_of_le_not_ge hab hba)).le
  have hlt : y < genericPoint Y := lt_of_le_not_ge (ht y) fun hh ↦ by
    have := hmono hh
    omega
  have hall (z : Y) (hz : y < z) : IsMax z := by
    apply isMax_iff_forall_not_lt.mpr
    intro w hw
    have := ε.strictMono hz
    have := ε.strictMono hw
    have := hmono (ht w)
    omega
  have hle : coheight y ≤ (1 : ℕ) := coheight_le_coe_iff.mpr fun z hz ↦ by
    rw [(hall z hz).coheight_eq_zero]
    exact zero_lt_one
  have hh := coheight_eq_coe_add_one_iff (x := y) (n := 0)
  simpa only [Nat.cast_zero,zero_add] using hh.mpr
    ⟨lt_of_le_of_lt hle (by simp),⟨_,hlt,hm.coheight_eq_zero⟩,
      fun z hz ↦ le_of_eq (hall z hz).coheight_eq_zero⟩

/-- Stacks Project, Lemma 42.18.1, on integral varieties over any field:
proper pushforward of the principal cycle is the principal cycle of the
function-field norm. This is an equality of the actual algebraic cycles. -/
theorem proper_push_principal_of_equal_dimension [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [NoetherianSpace X] [NoetherianSpace Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y))
    (z : X.functionField) (hz : z ≠ 0) :
    AlgebraicCycle.map f (CycleDimensionFunction.ofField (f ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim (principalCycle z) = principalCycle (schemeFieldNorm f z) := by
  classical
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  change δ.dim (genericPoint X) = ε.dim (genericPoint Y) at hd
  ext y
  change (∑ᶠ x ∈ f ⁻¹' {y}, X.ord z x * ((AlgebraicCycle.mapCoeff f δ.dim ε.dim x : ℕ) : ℤ)) =
    Y.ord (schemeFieldNorm f z) y
  rw [← finsum_set_coe_eq_finsum_mem]
  by_cases hy : coheight y = 1
  · rw [proper_norm_order f s hd z hz y hy]
    apply finsum_congr
    intro x
    have hxy : f x.1 = y := x.prop
    have hx : δ.dim x.1 = ε.dim (f x.1) := (fieldDimension_eq_above_divisor f s hd hy hxy).trans (congrArg ε.dim hxy.symm)
    simp [AlgebraicCycle.mapCoeff,hx,mul_comm]
  · rw [Y.ord_eq_zero_of_coheight_neq_one hy (schemeFieldNorm f z)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    by_cases hx0 : X.ord z x.1 = 0
    · rw [hx0,zero_mul]
    have hx := dimension_order_support δ z hx0
    have hxy : f x.1 = y := x.prop
    have hdne : δ.dim x.1 ≠ ε.dim (f x.1) := by
      intro he
      apply hy
      apply coheight_one_of_dimension_step ε
      rw [← hd,hx,he,hxy]
    simp [AlgebraicCycle.mapCoeff,hdne]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
