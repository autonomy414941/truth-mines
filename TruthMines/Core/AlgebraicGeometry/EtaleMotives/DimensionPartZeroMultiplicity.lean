/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DimensionPartLineCap
/-! # Generic regularity and multiplicity in an expected-dimensional line section -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
local instance (x : X) : Fintype (minimalPrimes (X.presheaf.stalk x)) :=
  (minimalPrimes.finite_of_isNoetherianRing (X.presheaf.stalk x)).fintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem dimensionCut_value (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η : genericPoints X, δ.dim η.val = k+1 → sectionOnComponent s η ≠ 0) (x : X) :
    (dimensionSectionIntersection δ k hM s h).val x =
      ∑ η : {η : genericPoints X // η.val ⤳ x}, (genericMultiplicity X η.1.val : ℤ) *
        (dimensionSectionCut δ k hM s h η.val).val x := by
  let c := fun η : genericPoints X ↦ (dimensionSectionCut δ k hM s h η).val
  have hs : (dimensionSectionIntersection δ k hM s h).val = ∑ η : genericPoints X, (genericMultiplicity X η.val : ℤ) • c η := by
    change (degreeCycles δ k).subtype _ = _
    simp only [dimensionSectionIntersection,map_sum,map_zsmul]; rfl
  rw [hs]
  apply componentCycleSum_apply
  intro η z hz
  dsimp [c,dimensionSectionCut]
  split_ifs with hd
  · exact componentSectionCycle_outside hM s η (h η hd) z hz
  · rfl

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
private theorem dimPart_coheight (δ : CycleDimensionFunction X) (k : ℤ) (hX : ∀ t,δ.dim t ≤ k+1)
    (x : X) (hx : δ.dim x = k) : coheight x = 0 ∨ coheight x = 1 := by
  by_cases hm : IsMax x
  · exact Or.inl hm.coheight_eq_zero
  · right
    have hall (z : X) (hz : x < z) : IsMax z := by
      apply isMax_iff_forall_not_lt.mpr
      intro w hw
      have := δ.strictMono hz
      have := δ.strictMono hw
      have := hX w
      omega
    have hle : coheight x ≤ (1 : ℕ) := coheight_le_coe_iff.mpr fun z hz ↦ by
      rw [(hall z hz).coheight_eq_zero]; exact zero_lt_one
    obtain ⟨z,hz⟩ := not_forall.mp (fun t ↦ hm (isMax_iff_forall_not_lt.mpr t))
    have hl := not_not.mp hz
    simpa only [Nat.cast_zero,zero_add] using (coheight_eq_coe_add_one_iff (x:=x) (n:=0)).mpr
      ⟨lt_of_le_of_lt hle (by simp),⟨z,hl,(hall z hl).coheight_eq_zero⟩,
        fun t ht ↦ le_of_eq (hall t ht).coheight_eq_zero⟩

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
private theorem dimPart_through (δ : CycleDimensionFunction X) (k : ℤ) (hX : ∀ t,δ.dim t ≤ k+1)
    (x : X) (hx : δ.dim x=k) (hz : coheight x=1)
    (η : {η : genericPoints X // η.val ⤳ x}) : δ.dim η.1.val=k+1 := by
  have hl : x ≤ η.1.val := Scheme.le_iff_specializes.mpr η.prop
  have hn : ¬ η.1.val ≤ x := fun hh ↦ by
    have e : x = η.1.val := ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp hl)).eq
    have := e ▸ hz
    simp [coheight_eq_zero_of_component_generic η.1.prop] at this
  have := δ.strictMono (lt_of_le_not_ge hl hn)
  have := hX η.1.val
  omega

/-- On the stratum one degree below the maximal dimension the cycle from the
top components has the full scheme-theoretic length wherever the equation
is regular, also for nonreduced ambient schemes and mixed dimensions. -/
theorem dimensionSectionCut_order (δ : CycleDimensionFunction X) (k : ℤ) (hX : ∀ t, δ.dim t ≤ k+1)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η : genericPoints X,δ.dim η.val=k+1 → sectionOnComponent s η ≠ 0)
    (x : X) (hx : δ.dim x=k) (e : RationalFrame M) (he : x ∈ e.U)
    (hreg : sectionLocalEquation s e he ∈ nonZeroDivisors (X.presheaf.stalk x)) :
    (dimensionSectionIntersection δ k hM s h).val x =
      ((Ring.ord (X.presheaf.stalk x) (sectionLocalEquation s e he)).toNat : ℤ) := by
  rw [dimensionCut_value]
  rcases dimPart_coheight δ k hX x hx with hz|hz
  · let : Ring.KrullDimLE 0 (X.presheaf.stalk x) := krullDimLE_of_coheight_le (by simpa using hz.le)
    let : IsArtinianRing (X.presheaf.stalk x) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
    have hu := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hreg
    rw [show Ring.ord (X.presheaf.stalk x) (sectionLocalEquation s e he) = 0 from length_quotient_unit_zero _ hu]
    simp only [ENat.toNat_zero,Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro η _
    have hp : x ≤ η.1.val := Scheme.le_iff_specializes.mpr η.prop
    have e : η.1.val = x := ((Scheme.le_iff_specializes.mp hp).antisymm
      (Scheme.le_iff_specializes.mp (coheight_eq_zero.mp hz hp))).eq
    have hn : δ.dim η.1.val ≠ k+1 := by rw [e,hx]; omega
    simp [dimensionSectionCut,hn]
  · let : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hz.le
    let v := fun (η : {η : genericPoints X // η.val ⤳ x}) ↦
      (genericMultiplicity X η.1.val : ℤ) * (dimensionSectionCut δ k hM s h η.1).val x
    refine Eq.trans ((stalkMinimalComponents x).sum_comp v).symm ?_
    rw [ord_associativity _ hreg]
    apply Finset.sum_congr rfl
    intro p _
    let η := stalkMinimalComponents x p
    have heq : X.fromSpecStalk x (componentPrime p) = η.1.val := rfl
    have hℓ := localRingMultiplicity_eq_length_stalk x (componentPrime p)
    rw [heq] at hℓ
    have hm : (localRingMultiplicity (componentPrime p)).toNat = genericMultiplicity X η.1.val := congrArg ENat.toNat hℓ
    have hd := dimPart_through δ k hX x hx hz η
    change (genericMultiplicity X η.1.val : ℤ) * _ = ((localRingMultiplicity (componentPrime p)).toNat : ℤ) * _
    rw [hm]; congr 1
    change (dimensionSectionCut δ k hM s h η.1).val x = _
    simp only [dimensionSectionCut,hd,dite_eq_left]
    exact componentSectionCycle_order_at hM s η.1 (h η.1 hd) x hz (componentPrime p) heq η.prop e he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
