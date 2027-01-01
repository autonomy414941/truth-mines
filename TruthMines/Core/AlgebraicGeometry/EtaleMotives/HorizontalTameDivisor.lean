/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VerticalTameDivisor

/-! # The actual horizontal divisor cut by a global regular function -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

local instance topOpenNonempty (Y : Scheme.{u}) [IsIntegral Y] : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y,trivial⟩⟩

/-- The regular function restricted to the reduced closure is viewed directly in that
scheme's function field. On a component contained in its zero locus this is zero,
whose principal cycle is zero by definition. -/
def scalarBranchCycle (t : Γ(X,⊤)) (x : X) : AlgebraicCycle X ℤ :=
  let W := pointClosure X x
  W.divisor (W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t))

theorem scalarBranchCycle_outside (t : Γ(X,⊤)) (x z : X) (hn : ¬x ⤳ z) :
    scalarBranchCycle t x z = 0 := by
  apply cycleExtend_apply_outside (X := (pointClosure X x).carrier) (Y := X)
  change z ∉ Set.range (pointClosure X x).inclusion
  rw [pointClosure_range]
  exact fun h ↦ hn (specializes_iff_mem_closure.mpr h)

theorem component_regular_function_at_stalk (W : IntegralSubscheme X) (t : Γ(X,⊤)) (w : W.carrier) :
    W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t) =
      algebraMap (W.carrier.presheaf.stalk w) W.carrier.functionField
        (W.inclusion.stalkMap w (X.presheaf.germ ⊤ (W.inclusion w) trivial t)) := by
  rw [← W.carrier.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := w) trivial]
  apply congrArg (algebraMap _ W.carrier.functionField)
  exact (congr($(CommRingCat.hom_ext_iff.mp (W.inclusion.germ_stalkMap ⊤ w trivial)) t)).symm

theorem scalarBranchCycle_flag (t : Γ(X,⊤)) (f : X.functionFieldˣ) (z : X) (hz : coheight z = 2)
    (p : PrimeSpectrum (X.presheaf.stalk z)) :
    let x := X.fromSpecStalk z p
    let r := X.presheaf.germ ⊤ z trivial t
    X.ord f.val x * scalarBranchCycle t x z =
      if p.asIdeal.height = 1 ∧ r ∉ p.asIdeal then
        X.ord f.val x * ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal r)).toNat : ℤ) else 0 := by
  let x := X.fromSpecStalk z p
  let W := pointClosure X x
  have hr : z ∈ Set.range W.inclusion := by
    rw [pointClosure_range]; exact specializes_iff_mem_closure.mp (stalkPrime_generizes z p)
  obtain ⟨w,hw⟩ := hr
  have H (z' : X) (he : z' = W.inclusion w) (q : PrimeSpectrum (X.presheaf.stalk z'))
      (hq : X.fromSpecStalk z' q = x) (hz₂ : coheight z' = 2) :
      let r := X.presheaf.germ ⊤ z' trivial t
      X.ord f.val x * scalarBranchCycle t x z' =
        if q.asIdeal.height = 1 ∧ r ∉ q.asIdeal then
          X.ord f.val x * ((Ring.ord (_ ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal r)).toNat : ℤ) else 0 := by
    subst z'
    have e := stalkKernelPrime_eq_of_generic W.inclusion w q (hq.trans (pointClosure_generic x).symm)
    subst q
    let r := X.presheaf.germ ⊤ (W.inclusion w) trivial t
    let p' := stalkKernelPrime W.inclusion w
    have hdim : coheight x = p'.asIdeal.height := hq ▸ stalkFlag_coheight (W.inclusion w) p'
    let v := W.inclusion.stalkMap w r
    let F := W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t)
    have hb : scalarBranchCycle t x (W.inclusion w) = W.carrier.ord F w :=
      cycleExtend_apply_image (X := W.carrier) (Y := X) _ _ w
    have hv : F = algebraMap _ W.carrier.functionField v := component_regular_function_at_stalk W t w
    change _ * scalarBranchCycle t x (W.inclusion w) =
      if p'.asIdeal.height = 1 ∧ r ∉ p'.asIdeal then _ else 0
    rw [hb,hv]
    by_cases hh : p'.asIdeal.height = 1
    · have hc := stalkFlag_component_coheight W w hz₂ (by rw [pointClosure_generic]; exact hdim.trans hh)
      by_cases hmem : r ∈ p'.asIdeal
      · have hzero : v = 0 := hmem
        rw [if_neg (fun h ↦ h.2 hmem),hzero,map_zero]
        simp
      · have hne : v ≠ 0 := hmem
        rw [if_pos ⟨hh,hmem⟩,ord_of_local_equation hc hne,
          component_stalk_order W w p' (stalkKernelPrime_point W.inclusion w) r]
    · rw [if_neg (fun h ↦ hh h.1),X.ord_eq_zero_of_coheight_neq_one (fun h ↦ hh (hdim.symm.trans h))]
      simp
  exact H z hw.symm p rfl hz

theorem scalarBranchCycle_sum_at (t : Γ(X,⊤)) (f : X.functionFieldˣ) (z : X) (hz : coheight z = 2) :
    (∑ᶠ x : X, X.ord f.val x * scalarBranchCycle t x z) =
      ∑ᶠ p : PrimeSpectrum (X.presheaf.stalk z),
        if p.asIdeal.height = 1 ∧ X.presheaf.germ ⊤ z trivial t ∉ p.asIdeal then
          X.ord f.val (X.fromSpecStalk z p) *
            ((Ring.ord (_ ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal (X.presheaf.germ ⊤ z trivial t))).toNat : ℤ) else 0 := by
  let j := X.fromSpecStalk z
  let F := fun x : X ↦ X.ord f.val x * scalarBranchCycle t x z
  calc (∑ᶠ x : X, F x) = ∑ᶠ x ∈ Set.range j, F x := by
         rw [finsum_mem_def]
         apply finsum_congr
         intro x
         by_cases hx : x ∈ Set.range j
         · rw [Set.indicator_of_mem hx]
         · rw [Set.indicator_of_notMem hx]
           apply mul_eq_zero_of_right
           apply scalarBranchCycle_outside
           intro h
           exact hx (by change x ∈ Set.range (X.fromSpecStalk z); rw [Scheme.range_fromSpecStalk]; exact h)
       _ = ∑ᶠ p, F (j p) := finsum_mem_range j.isEmbedding.injective
       _ = _ := finsum_congr fun p ↦ scalarBranchCycle_flag t f z hz p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
