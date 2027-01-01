/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricDivisorialFlag

/-! # The branch residue order is the order on the actual reduced component -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restrict a local quotient whose numerator and denominator have nonzero
images on the integral source. The resulting fraction is computed in the
actual function field of that source. -/
theorem restrictRationalUnit_fraction (f : Y ⟶ X) (w : Y)
    (a b : X.presheaf.stalk (f w)) (ha : f.stalkMap w a ≠ 0) (hb : f.stalkMap w b ≠ 0)
    (q : stalkRationalUnits X (f (genericPoint Y)))
    (hq : q.val.val = algebraMap _ X.functionField a / algebraMap _ X.functionField b) :
    (restrictRationalUnit f q).val = algebraMap _ Y.functionField (f.stalkMap w a) /
      algebraMap _ Y.functionField (f.stalkMap w b) := by
  let η := genericPoint Y
  let h := (genericPoint_spec Y).specializes (Set.mem_univ w)
  let hX := f.base.hom.map_specializes h
  let ψ := X.presheaf.stalkSpecializes hX
  have hv (t : X.presheaf.stalk (f w)) :
      f.stalkMap η (ψ t) = algebraMap _ Y.functionField (f.stalkMap w t) :=
    f.stalkSpecializes_stalkMap_apply η w h t
  have hu (t : X.presheaf.stalk (f w)) (ht : f.stalkMap w t ≠ 0) : IsUnit (ψ t) := by
    apply isUnit_of_map_unit (f.stalkMap η).hom _
    exact isUnit_iff_ne_zero.mpr ((hv t) ▸ (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ht)
  let u := (hu a ha).unit / (hu b hb).unit
  have he : stalkUnitRangeEquiv (f η) u = q := by
    apply Subtype.ext
    apply Units.ext
    change algebraMap _ X.functionField u.val = q.val.val
    rw [hq]
    change algebraMap _ X.functionField (((hu a ha).unit / (hu b hb).unit).val) = _
    change ((Units.map (algebraMap _ X.functionField).toMonoidHom) ((hu a ha).unit / (hu b hb).unit)).val = _
    rw [map_div,Units.val_div_eq_div_val]
    change algebraMap _ X.functionField (hu a ha).unit.val / algebraMap _ X.functionField (hu b hb).unit.val = _
    rw [IsUnit.unit_spec,IsUnit.unit_spec,generize_algebraMap hX,generize_algebraMap hX]
  rw [← he]
  change f.stalkMap η ((stalkUnitRangeEquiv (f η)).symm (stalkUnitRangeEquiv (f η) u)).val = _
  rw [MulEquiv.symm_apply_apply]
  change f.stalkMap η (((hu a ha).unit / (hu b hb).unit).val) = _
  change (Units.map (f.stalkMap η).hom.toMonoidHom ((hu a ha).unit / (hu b hb).unit)).val = _
  rw [map_div,Units.val_div_eq_div_val]
  change f.stalkMap η (hu a ha).unit.val / f.stalkMap η (hu b hb).unit.val = _
  rw [IsUnit.unit_spec,IsUnit.unit_spec,hv,hv]

section Component
variable [_root_.AlgebraicGeometry.IsNoetherian X]

theorem stalkFlag_component_coheight (W : IntegralSubscheme X) (w : W.carrier)
    (hz : coheight (W.inclusion w) = 2) (hx : coheight (W.inclusion (genericPoint W.carrier)) = 1) :
    coheight w = 1 := by
  let z := W.inclusion w
  let p := stalkKernelPrime W.inclusion w
  have hd : ringKrullDim (X.presheaf.stalk z) = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
  have hp : p.asIdeal.height = 1 := by
    rw [← stalkFlag_coheight z p,stalkKernelPrime_point]; exact hx
  have hr := (Ring.krullDimLE_iff.mp (surfacePrimeQuotient_krullDimLE hd p hp))
  have he := ringKrullDim_eq_of_ringEquiv (closedComponentStalkEquiv W w)
  rw [ringKrullDim_stalk_eq_coheight] at he
  have hle : coheight w ≤ 1 := by exact_mod_cast he ▸ hr
  refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr ?_)
  intro h0
  have hw : w = genericPoint W.carrier := by
    simpa [genericPoints_eq_singleton] using (mem_genericPoints_iff_coheight_zero w).mpr h0
  rw [hw,hx] at hz
  exact (by decide : (1 : ℕ∞) ≠ 2) hz

/-- At a genuine height-two point on a height-one integral component,
the intrinsic second flag order is exactly the geometric order of the
actual meromorphic restriction to the component. -/
theorem residueFractionOrder_eq_restrictedOrd (W : IntegralSubscheme X) (w : W.carrier)
    (hz : coheight (W.inclusion w) = 2) (hx : coheight (W.inclusion (genericPoint W.carrier)) = 1)
    (q : stalkRationalUnits X (W.inclusion (genericPoint W.carrier))) :
    let z := W.inclusion w
    let p := stalkKernelPrime W.inclusion w
    let hd : ringKrullDim (X.presheaf.stalk z) = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
    let hp : p.asIdeal.height = 1 := by rw [← stalkFlag_coheight z p,stalkKernelPrime_point]; exact hx
    let hq : isLocalFractionUnit p q.val.val := (localFractionUnit_iff_geometric z p q.val).mpr (by
      rw [stalkKernelPrime_point]; exact q.prop)
    residueFractionOrder hd p hp q.val.val hq = W.carrier.ord (restrictRationalUnit W.inclusion q).val w := by
  classical
  dsimp only
  let z := W.inclusion w
  let p := stalkKernelPrime W.inclusion w
  let hq : isLocalFractionUnit p q.val.val := (localFractionUnit_iff_geometric z p q.val).mpr (by
    rw [stalkKernelPrime_point]; exact q.prop)
  obtain ⟨a,b,_,_,eqv,m⟩ := avoid_primes_fraction q.val.val q.val.ne_zero {p} (Set.finite_singleton p)
    (by simpa using hq)
  obtain ⟨ha,hb⟩ := m p (by simp)
  have ha' : W.inclusion.stalkMap w a ≠ 0 := ha
  have hb' : W.inclusion.stalkMap w b ≠ 0 := hb
  have hr := restrictRationalUnit_fraction W.inclusion w a b ha' hb' q eqv.symm
  rw [hr,ord_of_local_fraction (stalkFlag_component_coheight W w hz hx) ha' hb']
  have hd : ringKrullDim (X.presheaf.stalk z) = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
  have hp : p.asIdeal.height = 1 := by rw [← stalkFlag_coheight z p,stalkKernelPrime_point]; exact hx
  have he' (x : X.functionField) (h : isLocalFractionUnit p x)
      (he : x = algebraMap _ X.functionField a / algebraMap _ X.functionField b) :
      residueFractionOrder hd p hp x h = ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) -
        ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b)).toNat : ℤ) := by
    subst x
    exact residueFractionOrder_of_fraction hd p hp ha hb
  rw [he' q.val.val hq eqv.symm,component_stalk_order W w p (stalkKernelPrime_point W.inclusion w) a,
    component_stalk_order W w p (stalkKernelPrime_point W.inclusion w) b]

end Component
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
