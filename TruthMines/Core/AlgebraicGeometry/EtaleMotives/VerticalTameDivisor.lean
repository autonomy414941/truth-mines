/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricTameFunction

/-! # Vertical tame boundaries as a finite sum of principal cycles -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]

theorem basicOpen_stalk_prime_iff (t : Γ(X,⊤)) (z : X) (p : PrimeSpectrum (X.presheaf.stalk z)) :
    X.fromSpecStalk z p ∈ X.basicOpen t ↔ X.presheaf.germ ⊤ z trivial t ∉ p.asIdeal := by
  let x := X.fromSpecStalk z p
  let h := stalkPrime_generizes z p
  let r := X.presheaf.germ ⊤ z trivial t
  have hg : X.presheaf.stalkSpecializes h r = X.presheaf.germ ⊤ x trivial t :=
    congr($(CommRingCat.hom_ext_iff.mp (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial h)) t)
  rw [X.mem_basicOpen t x trivial,←hg]
  let e := stalkFlagEquiv z p
  have hu (v : X.presheaf.stalk x) : IsUnit v ↔ IsUnit (e v) :=
    ⟨fun h ↦ h.map e,fun h ↦ (e.symm_apply_apply v) ▸ h.map e.symm⟩
  rw [hu,show e (X.presheaf.stalkSpecializes h r) = _ from stalkFlagEquiv_specializes z p r]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ _ r

/-- Above a prime divisor in the zero locus we take its genuine principal cycle in X;
nothing is placed on a horizontal component. -/
def verticalCurveCycle (t : Γ(X,⊤)) (a b : X.functionFieldˣ) (x : X) : AlgebraicCycle X ℤ :=
  if h : coheight x = 1 ∧ x ∉ X.basicOpen t then
    let W := pointClosure X x
    W.divisor (primeCurveTameFunction s W (by rw [pointClosure_generic]; exact h.1) a b).val
  else 0

theorem verticalCurveCycle_zero_of_not_specializes (t : Γ(X,⊤)) (a b : X.functionFieldˣ) (x z : X)
    (hn : ¬ x ⤳ z) : verticalCurveCycle s t a b x z = 0 := by
  unfold verticalCurveCycle
  split_ifs
  · apply cycleExtend_apply_outside (X := (pointClosure X x).carrier) (Y := X)
    change z ∉ Set.range (pointClosure X x).inclusion
    rw [pointClosure_range]
    exact fun h ↦ hn (specializes_iff_mem_closure.mpr h)
  · rfl

theorem verticalCurveCycle_flag (t : Γ(X,⊤)) (a b : X.functionFieldˣ) (z : X) (hz : coheight z = 2)
    (p : PrimeSpectrum (X.presheaf.stalk z)) :
    let R := X.presheaf.stalk z
    letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
    letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
    let hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
    verticalCurveCycle s t a b (X.fromSpecStalk z p) z =
      if X.presheaf.germ ⊤ z trivial t ∈ p.asIdeal then surfaceFlag k R hd p a b else 0 := by
  let x := X.fromSpecStalk z p
  let W := pointClosure X x
  have hr : z ∈ Set.range W.inclusion := by
    rw [pointClosure_range]; exact specializes_iff_mem_closure.mp (stalkPrime_generizes z p)
  obtain ⟨w,hw⟩ := hr
  have hs : (stalkKernelPrime W.inclusion w).asIdeal.height = 1 ↔ coheight x = 1 := by
    rw [← stalkFlag_coheight,stalkKernelPrime_point,pointClosure_generic]
  have H (z' : X) (hz' : z' = W.inclusion w) (q : PrimeSpectrum (X.presheaf.stalk z'))
      (hq : X.fromSpecStalk z' q = x) (hz₂ : coheight z' = 2) :
      let R := X.presheaf.stalk z'
      letI : Algebra k R := (ChowPush.stalkScalar s z').hom.toAlgebra
      letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z'
      let hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz₂]; rfl
      verticalCurveCycle s t a b x z' =
        if X.presheaf.germ ⊤ z' trivial t ∈ q.asIdeal then surfaceFlag k R hd q a b else 0 := by
    subst z'
    have eq := stalkKernelPrime_eq_of_generic W.inclusion w q (hq.trans (pointClosure_generic x).symm)
    subst q
    dsimp only
    have hc : x ∈ X.basicOpen t ↔ _ := hq ▸ basicOpen_stalk_prime_iff t (W.inclusion w) (stalkKernelPrime W.inclusion w)
    by_cases hx : coheight x = 1
    · by_cases hh : x ∈ X.basicOpen t
      · rw [if_neg (hc.mp hh)]
        simp [verticalCurveCycle,hh]
      · have hm := Classical.not_not.mp (fun n ↦ hh (hc.mpr n))
        rw [if_pos hm]
        unfold verticalCurveCycle
        rw [dif_pos ⟨hx,hh⟩]
        exact (cycleExtend_apply_image (X := W.carrier) (Y := X) _ _ w).trans
          (surfaceFlag_eq_primeCurve_order s W w hz₂ (by rw [pointClosure_generic]; exact hx) a b).symm
    · have hn : (stalkKernelPrime W.inclusion w).asIdeal.height ≠ 1 := fun ht ↦ hx (hs.mp ht)
      simp [verticalCurveCycle,hx,surfaceFlag,hn]
  exact H z hw.symm p rfl hz

/-- The geometric global sum at a height-two center can be read on the actual stalk. -/
theorem verticalCurveCycle_sum_at (t : Γ(X,⊤)) (a b : X.functionFieldˣ) (z : X) (hz : coheight z = 2) :
    let R := X.presheaf.stalk z
    letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
    letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
    let hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
    (∑ᶠ x : X, verticalCurveCycle s t a b x z) =
      ∑ᶠ p : PrimeSpectrum R, if X.presheaf.germ ⊤ z trivial t ∈ p.asIdeal then surfaceFlag k R hd p a b else 0 := by
  let j := X.fromSpecStalk z
  let F := fun x : X ↦ verticalCurveCycle s t a b x z
  calc (∑ᶠ x : X, F x) = ∑ᶠ x ∈ Set.range j, F x := by
         rw [finsum_mem_def]
         apply finsum_congr
         intro x
         by_cases hx : x ∈ Set.range j
         · rw [Set.indicator_of_mem hx]
         · rw [Set.indicator_of_notMem hx]
           apply verticalCurveCycle_zero_of_not_specializes
           intro h
           exact hx (by change x ∈ Set.range (X.fromSpecStalk z); rw [Scheme.range_fromSpecStalk]; exact h)
       _ = ∑ᶠ p, F (j p) := finsum_mem_range j.isEmbedding.injective
       _ = _ := finsum_congr fun p ↦ verticalCurveCycle_flag s t a b z hz p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
