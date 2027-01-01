/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentSectionIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatComponentDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperPrincipalIntersection

/-! # Proper section intersections on a possibly nonreduced scheme
The divisor of an invertible sheaf section on the fundamental cycle sees all
generic multiplicities. At a codimension-one point its coefficient is the
index of the local scalar equation, not necessarily the length of its quotient. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] {M : T.Modules}
local instance : Fintype (genericPoints T) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
local instance (z : T) : Fintype (minimalPrimes (T.presheaf.stalk z)) :=
  (minimalPrimes.finite_of_isNoetherianRing (T.presheaf.stalk z)).fintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev sectionOnComponent (s : Γ(M,⊤)) (η : genericPoints T) :
    Γ((Scheme.Modules.pullback (pointClosure T η.val).inclusion).obj M, ⊤) :=
  pullModuleSection (pointClosure T η.val).inclusion M ⊤ s

def componentSectionCycle (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (η : genericPoints T) (h : sectionOnComponent s η ≠ 0) : AlgebraicCycle T ℤ :=
  let W := pointClosure T η.val
  cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    (cartierWeilCycle W.carrier (sectionZeroCartier (isRankOneSchemeModule_pullback W.inclusion hM) _ h))

/-- Intersect the actual (multiplicity-weighted) fundamental cycle with a
section that is not identically zero on any reduced irreducible component. -/
def fundamentalSectionIntersection (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η, sectionOnComponent s η ≠ 0) : AlgebraicCycle T ℤ :=
  ∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • componentSectionCycle hM s η (h η)

theorem componentSectionCycle_outside (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (η : genericPoints T) (h : sectionOnComponent s η ≠ 0) (z : T) (hz : ¬η.val ⤳ z) :
    componentSectionCycle hM s η h z = 0 := by
  apply cycleExtend_apply_outside (X := (pointClosure T η.val).carrier) (Y := T)
  change z ∉ Set.range (pointClosure T η.val).inclusion
  rw [pointClosure_range]
  exact fun hs ↦ hz (specializes_iff_mem_closure.mpr hs)

private theorem componentSectionCycle_order (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (η : genericPoints T) (h : sectionOnComponent s η ≠ 0)
    (w : (pointClosure T η.val).carrier) (hz : coheight ((pointClosure T η.val).inclusion w) = 1)
    (p : PrimeSpectrum (T.presheaf.stalk ((pointClosure T η.val).inclusion w)))
    (hp : T.fromSpecStalk _ p = η.val) (e : RationalFrame M) (he : (pointClosure T η.val).inclusion w ∈ e.U) :
    componentSectionCycle hM s η h ((pointClosure T η.val).inclusion w) =
      ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk _ (sectionLocalEquation s e he))).toNat : ℤ) := by
  let W := pointClosure T η.val
  let hN := isRankOneSchemeModule_pullback W.inclusion hM
  let b := pointFrame hN w
  have hw := integral_component_coheight_one W w (by rw [pointClosure_generic]; exact η.prop) hz
  refine (cycleExtend_apply_image (X := W.carrier) (Y := T)
    ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    (cartierWeilCycle W.carrier (sectionZeroCartier hN (sectionOnComponent s η) h)) w).trans ?_
  rw [sectionZeroCartier_length _ _ h b (mem_pointFrame hN w) hw]
  apply congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ))
  exact (pulledSectionLocalEquation_ord W.inclusion s e b he (mem_pointFrame hN w)).trans
    (component_stalk_order W w p (hp.trans (pointClosure_generic η.val).symm) _).symm

private theorem sectionLocalEquation_not_in_component (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (η : genericPoints T) (h : sectionOnComponent s η ≠ 0) (z : T) (p : PrimeSpectrum (T.presheaf.stalk z))
    (hp : T.fromSpecStalk z p = η.val) (hηz : η.val ⤳ z)
    (e : RationalFrame M) (he : z ∈ e.U) : sectionLocalEquation s e he ∉ p.asIdeal := by
  let W := pointClosure T η.val
  obtain ⟨w,rfl⟩ : z ∈ Set.range W.inclusion := by rw [pointClosure_range]; exact hηz.mem_closure
  intro hmem
  let hN := isRankOneSchemeModule_pullback W.inclusion hM
  let b := pointFrame hN w
  have eqp := stalkKernelPrime_eq_of_generic W.inclusion w p (hp.trans (pointClosure_generic η.val).symm)
  have hzero : W.inclusion.stalkMap w (sectionLocalEquation s e he) = 0 := by
    change sectionLocalEquation s e he ∈ (stalkKernelPrime W.inclusion w).asIdeal
    rw [eqp]; exact hmem
  obtain ⟨v,hv⟩ := pulledSectionLocalEquation W.inclusion s e b he (mem_pointFrame hN w)
  rw [hzero,zero_mul] at hv
  have hq := algebraMap_sectionLocalEquation (sectionOnComponent s η) b (mem_pointFrame hN w)
  rw [hv,map_zero] at hq
  exact rationalSectionCoordinate_ne_zero hN _ h b hq.symm

private theorem sectionLocalEquation_avoids_components (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η, sectionOnComponent s η ≠ 0) (e : RationalFrame M) {z : T} (he : z ∈ e.U) :
    ∀ p ∈ minimalPrimes (T.presheaf.stalk z), sectionLocalEquation s e he ∉ p := by
  intro p hp
  let η := stalkMinimalComponents z ⟨p,hp⟩
  exact sectionLocalEquation_not_in_component hM s η.1 (h η.1) z (componentPrime ⟨p,hp⟩) rfl η.2 e he

theorem componentSectionCycle_order_at (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (η : genericPoints T) (h : sectionOnComponent s η ≠ 0) (z : T) (hz : coheight z = 1)
    (p : PrimeSpectrum (T.presheaf.stalk z)) (hp : T.fromSpecStalk z p = η.val)
    (hηz : η.val ⤳ z) (e : RationalFrame M) (he : z ∈ e.U) :
    componentSectionCycle hM s η h z =
      ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk _ (sectionLocalEquation s e he))).toNat : ℤ) := by
  let W := pointClosure T η.val
  obtain ⟨w,rfl⟩ : z ∈ Set.range W.inclusion := by rw [pointClosure_range]; exact hηz.mem_closure
  exact componentSectionCycle_order hM s η h w hz p hp e he

theorem fundamentalSectionIntersection_at_point (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η, sectionOnComponent s η ≠ 0) (e : RationalFrame M) {z : T} (he : z ∈ e.U)
    (hz : coheight z = 1) :
    fundamentalSectionIntersection hM s h z =
      localEquationIndex (sectionLocalEquation s e he) (T.presheaf.stalk z) := by
  let : Ring.KrullDimLE 1 (T.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  rw [fundamentalSectionIntersection,componentCycleSum_apply _ (fun η ↦ componentSectionCycle_outside hM s η (h η))]
  let v := fun (η : {η : genericPoints T // η.val ⤳ z}) ↦
    (genericMultiplicity T η.1.val : ℤ) * componentSectionCycle hM s η.1 (h η.1) z
  refine Eq.trans ((stalkMinimalComponents z).sum_comp v).symm ?_
  rw [localParameterIndex_associativity _ (sectionLocalEquation_avoids_components hM s h e he)]
  simp only [localComponentLength_ring]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let η := stalkMinimalComponents z p
  have hℓ := localRingMultiplicity_eq_length_stalk z (componentPrime p)
  have heq : T.fromSpecStalk z (componentPrime p) = η.1.val := rfl
  rw [heq] at hℓ
  have hm : (localRingMultiplicity (componentPrime p)).toNat = genericMultiplicity T η.1.val :=
    congrArg ENat.toNat hℓ
  change (genericMultiplicity T η.1.val : ℤ) * _ =
    ((localRingMultiplicity (componentPrime p)).toNat : ℤ) * _
  rw [hm]
  congr 1
  exact componentSectionCycle_order_at hM s η.1 (h η.1) z hz (componentPrime p) heq η.2 e he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
