/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowGenericFiber

/-! # Proper pushforward of principal cycles with a dimension drop
In relative dimension one only the coefficient at the generic point of the
image can survive. This coefficient is the degree of the principal divisor
on the actual proper generic fiber. Larger dimension drops vanish directly. -/

@[expose] public noncomputable section
open Classical _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable [_root_.AlgebraicGeometry.IsNoetherian X]
variable (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
set_option backward.isDefEq.respectTransparency false

/-- The entire coefficient at the generic point in relative dimension one
vanishes. It is computed, including all inseparable degrees, on the proper
curve over the function field of the target. -/
theorem push_principal_generic_curve (z : X.functionField)
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y) + 1) :
    overPush f s (principalCycle z) (genericPoint Y) = 0 := by
  let y := genericPoint Y
  let G := f.fiber y
  let i := f.fiberι y
  let g := f.fiberToSpecResidueField y
  have : IsIntegral G := generic_fiber_integral f
  have : IsProper g := inferInstanceAs (IsProper (pullback.snd f _))
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace g
  have : _root_.AlgebraicGeometry.IsNoetherian G := ⟨⟩
  have : IsDominant i := dominant_of_hits_generic i (f.fiberι_fiberHomeo_symm y
    ⟨genericPoint X,map_generic_of_dominant f⟩)
  have hi := map_generic_of_dominant i
  let w := functionFieldMapOfGeneric i hi z
  have hcurve : (CycleDimensionFunction.ofField g).dim (genericPoint G) = 1 := by
    have h := fieldDimension_fiber f s y (genericPoint G)
    change (CycleDimensionFunction.ofField (f ≫ s)).dim (i (genericPoint G)) =
      (CycleDimensionFunction.ofField s).dim y + (CycleDimensionFunction.ofField g).dim (genericPoint G) at h
    rw [hi,hd] at h
    exact (add_left_cancel h).symm
  have hc : principalCycle w ∈ degreeCycles (.ofField g) 0 := by
    apply (mem_degreeCycles _ _ _).mpr
    intro v hv
    have h := dimension_order_support (.ofField g) w (show G.ord w v ≠ 0 from hv)
    rw [hcurve] at h
    omega
  have hp : AlgebraicCycle.degree g (principalCycle w) = 0 :=
    (degree_eq_pointPush g ⟨_,hc⟩).trans (congrArg (fun c ↦ c default) (proper_curve_principal_push_zero g hcurve w))
  change (∑ᶠ x ∈ f ⁻¹' {y}, X.ord z x * (AlgebraicCycle.mapCoeff f
    (CycleDimensionFunction.ofField (f ≫ s)).dim (CycleDimensionFunction.ofField s).dim x : ℤ)) = 0
  rw [← finsum_set_coe_eq_finsum_mem]
  refine Eq.trans ?_ hp
  change (∑ᶠ x : f ⁻¹' {y}, _) = ∑ᶠ v : G, g.residueDegree v • G.ord w v
  apply (finsum_eq_of_bijective (f.fiberHomeo y) (f.fiberHomeo y).bijective ?_).symm
  intro v
  change g.residueDegree v • G.ord w v = X.ord z (i v) * _
  have hv : G.ord w v = X.ord z (i v) := (generic_fiber_order f z v).choose_spec
  by_cases h0 : G.ord w v = 0
  · rw [← hv,h0,smul_zero,zero_mul]
  have hg0 : (CycleDimensionFunction.ofField g).dim v = 0 := (mem_degreeCycles _ _ _).mp hc v h0
  have hfy : f (i v) = y := (f.fiberHomeo y v).property
  have ha := fieldDimension_fiber f s y v
  have he : (CycleDimensionFunction.ofField (f ≫ s)).dim (i v) = (CycleDimensionFunction.ofField s).dim (f (i v)) := by
    change (CycleDimensionFunction.ofField (f ≫ s)).dim (i v) = _ + (CycleDimensionFunction.ofField g).dim v at ha
    rw [hg0,add_zero] at ha
    exact ha.trans (congrArg _ hfy.symm)
  rw [hv]
  change g.residueDegree v • X.ord z (i v) = X.ord z (i v) * ((if (CycleDimensionFunction.ofField (f ≫ s)).dim (i v) = (CycleDimensionFunction.ofField s).dim (f (i v)) then f.residueDegree (i v) else 0 : ℕ) : ℤ)
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn he)),← fiber_residueDegree f y v]
  simp [g,mul_comm]

/-- Stacks 42.18: in every positive relative dimension proper pushforward
annihilates the principal cycle on the integral source. -/
theorem proper_push_principal_of_dimension_drop (z : X.functionField)
    (hd : (CycleDimensionFunction.ofField s).dim (genericPoint Y) <
      (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X)) :
    overPush f s (principalCycle z) = 0 := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  change ε.dim (genericPoint Y) < δ.dim (genericPoint X) at hd
  ext y
  by_cases hh : y = genericPoint Y ∧ δ.dim (genericPoint X) = ε.dim (genericPoint Y) + 1
  · obtain ⟨rfl,hd'⟩ := hh
    exact push_principal_generic_curve f s z hd'
  change (∑ᶠ x ∈ f ⁻¹' {y}, X.ord z x * (AlgebraicCycle.mapCoeff f δ.dim ε.dim x : ℤ)) = 0
  rw [← finsum_set_coe_eq_finsum_mem]
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  by_cases hc : X.ord z x.1 = 0
  · rw [hc,zero_mul]
  have hx := dimension_order_support δ z hc
  have hfy : f x.1 = y := x.prop
  have he : δ.dim x.1 ≠ ε.dim (f x.1) := by
    intro eq
    rw [eq,hfy] at hx
    by_cases hy : y = genericPoint Y
    · exact hh ⟨hy,hy ▸ hx⟩
    have hle : y ≤ genericPoint Y := (genericPoint_spec Y).specializes (Set.mem_univ _)
    have hlt : y < genericPoint Y := lt_of_le_not_ge hle (fun h ↦ hy (Specializes.antisymm h hle).eq)
    have := ε.strictMono hlt
    omega
  simp [AlgebraicCycle.mapCoeff,he]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
