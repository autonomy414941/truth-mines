/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCartierIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricFlagResidue

/-! # Comparing the geometric intersection with the sum over local flags -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The coefficient on the closure of one component; an improper branch
is never used when its coefficient in the first cycle is nonzero. -/
def cartierBranchCycle (D : cartierDivisors X) (x : X) : AlgebraicCycle X ℤ :=
  let W := pointClosure X x
  if h : D.val x = 1 then
    cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
      (cartierWeilCycle W.carrier (cartierProperRestriction W.inclusion D
        (cartierGerm_one_of_point_eq D (pointClosure_generic x) h)))
  else 0

theorem properCartierCycle_val (x : X) (δ : CycleDimensionFunction X) (k : ℤ)
    (h : δ.dim ((pointClosure X x).inclusion (genericPoint (pointClosure X x).carrier)) = k+1)
    (D : cartierDivisors X) (hD : D.val x = 1) :
    ((pointClosure X x).properCartierCycle δ k h D
      (cartierGerm_one_of_point_eq D (pointClosure_generic x) hD)).val = cartierBranchCycle D x := by
  let W := pointClosure X x
  let δW := δ.onClosed W.inclusion
  have hdeg : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k
    change δ.dim (W.inclusion (genericPoint W.carrier)) = k + 1 at h
    omega
  subst k
  unfold cartierBranchCycle
  rw [dif_pos hD]
  rfl

theorem properCartierIntersection_coefficient (δ : CycleDimensionFunction X) (k : ℤ)
    (α : degreeCycles δ (k+1)) (D : cartierDivisors X) (hD : ∀ x, α.val x ≠ 0 → D.val x = 1) (z : X) :
    (properCartierIntersection δ k α D hD).val z = ∑ᶠ x : X, α.val x * cartierBranchCycle D x z := by
  classical
  let S := ((cycleFiniteEquiv X) α.val).support
  have hs : Function.support (fun x : X ↦ α.val x * cartierBranchCycle D x z) ⊆ S := by
    intro x hx
    apply Finsupp.mem_support_iff.mpr
    intro h
    exact hx (by change α.val x = 0 at h; exact mul_eq_zero_of_left h _)
  rw [finsum_eq_sum_of_support_subset _ hs]
  conv_rhs => rw [← Finset.sum_attach]
  let ev : degreeCycles δ k →+ ℤ :=
    ⟨⟨fun a ↦ a.val z,rfl⟩,fun _ _ ↦ rfl⟩
  change ev (S.attach.sum (properCartierSummand δ k α D hD)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold properCartierSummand
  rw [map_zsmul]
  have ha : α.val x.val ≠ 0 := Finsupp.mem_support_iff.mp x.prop
  have hd : δ.dim ((pointClosure X x.val).inclusion (genericPoint (pointClosure X x.val).carrier)) = k+1 := by
    rw [pointClosure_generic]; exact (mem_degreeCycles _ _ _).mp α.prop x.val ha
  have hu := cartierGerm_one_of_point_eq D (pointClosure_generic x.val) (hD x.val ha)
  change α.val x.val • (((pointClosure X x.val).properCartierCycle δ k hd D hu).val z) = _
  rw [properCartierCycle_val x.val δ k _ D (hD x.val ha),zsmul_eq_mul]
  simp

theorem cartierBranchCycle_outside (D : cartierDivisors X) (x z : X) (h : ¬ x ⤳ z) :
    cartierBranchCycle D x z = 0 := by
  dsimp only [cartierBranchCycle]
  split_ifs with ht
  · apply cycleExtend_apply_outside (X := (pointClosure X x).carrier) (Y := X)
    change z ∉ Set.range (pointClosure X x).inclusion
    rw [pointClosure_range]
    exact fun h' ↦ h (specializes_iff_mem_closure.mpr h')
  · rfl

theorem cartierBranchCycle_at (E : cartierDivisors X) (x : X) (hE : E.val x = 1)
    (w : (pointClosure X x).carrier) (g : stalkRationalUnits X ((pointClosure X x).inclusion
      (genericPoint (pointClosure X x).carrier)))
    (hg : E.val ((pointClosure X x).inclusion w) = principalCartierGerm X ((pointClosure X x).inclusion w) g.val) :
    cartierBranchCycle E x ((pointClosure X x).inclusion w) =
      (pointClosure X x).carrier.ord (restrictRationalUnit (pointClosure X x).inclusion g).val w := by
  dsimp only [cartierBranchCycle]
  rw [dite_eq_left hE]
  let W := pointClosure X x
  let C := cartierProperRestriction W.inclusion E (cartierGerm_one_of_point_eq E (pointClosure_generic x) hE)
  calc _ = cartierWeilCycle W.carrier C w := cycleExtend_apply_image (X:=W.carrier) (Y:=X) _ _ w
       _ = _ := by
         change (cartierGermOrder W.carrier w (C.val w)).toAdd = _
         rw [cartierProperRestriction_eq W.inclusion E _ w g hg,cartierGermOrder_principal]

theorem cartierBranch_product_flag (D E : cartierDivisors X) (z : X) (hz : coheight z = 2)
    (p : PrimeSpectrum (X.presheaf.stalk z)) (x : X) (hx : X.fromSpecStalk z p = x)
    (f g : X.functionFieldˣ)
    (hD : D.val x = principalCartierGerm X x f) (hE : E.val x = principalCartierGerm X x g)
    (hEz : E.val z = principalCartierGerm X z g)
    (proper : coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    cartierWeilCycle X D x * cartierBranchCycle E x z =
      meromorphicFlagOrder (by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl) p f.val g.val := by
  classical
  have hz' : z ∈ Set.range (pointClosure X x).inclusion := by
    rw [pointClosure_range]; exact specializes_iff_mem_closure.mp (hx ▸ stalkPrime_generizes z p)
  obtain ⟨w,rfl⟩ := hz'
  let W := pointClosure X x
  let z := W.inclusion w
  have hp' : stalkKernelPrime W.inclusion w = p :=
    stalkKernelPrime_eq_of_generic W.inclusion w p (hx.trans (pointClosure_generic x).symm)
  subst p
  let p := stalkKernelPrime W.inclusion w
  have hf : cartierWeilCycle X D x = X.ord f.val x := by
    change (cartierGermOrder X x (D.val x)).toAdd = _
    rw [hD,cartierGermOrder_principal]
  rw [hf]
  by_cases hp : p.asIdeal.height = 1
  · have hc : coheight x = 1 := hx ▸ (stalkFlag_coheight z p).trans hp
    by_cases hu : E.val x = 1
    · have hum : g ∈ stalkRationalUnits X x := (QuotientGroup.eq_one_iff _).mp (hE.symm.trans hu)
      let g' : stalkRationalUnits X (W.inclusion (genericPoint W.carrier)) :=
        ⟨g,by rw [pointClosure_generic]; exact hum⟩
      have hr := residueFractionOrder_eq_restrictedOrd W w hz (by rw [pointClosure_generic]; exact hc) g'
      have hl : isLocalFractionUnit p g.val := (localFractionUnit_iff_geometric z p g).mpr (by rw [hx]; exact hum)
      rw [cartierBranchCycle_at E x hu w g' hEz]
      change _ = meromorphicFlagOrder _ p f.val g.val
      rw [meromorphicFlagOrder,dite_eq_left hp,dite_eq_left hl,hr,heightOneFractionOrder_eq_schemeOrd _ _ _ f.val f.ne_zero,hx]
    · have hf1 := (proper hc).resolve_right hu
      have hfu : f ∈ stalkRationalUnits X x := (QuotientGroup.eq_one_iff _).mp (hD.symm.trans hf1)
      have hzero : X.ord f.val x = 0 := stalkRationalUnits_le_orderKer X x hfu
      have hlu := (localFractionUnit_iff_geometric z p f).mpr (by rw [hx]; exact hfu)
      rw [hzero,zero_mul,meromorphicFlagOrder_zero_of_first_unit _ _ _ _ f.ne_zero hlu]
  · have hxc : coheight x ≠ 1 := fun h ↦ hp ((stalkFlag_coheight z p).symm.trans (hx ▸ h))
    rw [X.ord_eq_zero_of_coheight_neq_one hxc _,zero_mul,meromorphicFlagOrder,dite_eq_right hp]

theorem cartierBranch_finsum_at (D E : cartierDivisors X) (z : X) (hz : coheight z = 2)
    (f g : X.functionFieldˣ)
    (hD : ∀ x : X, x ⤳ z → D.val x = principalCartierGerm X x f)
    (hE : ∀ x : X, x ⤳ z → E.val x = principalCartierGerm X x g)
    (proper : ∀ x : X, coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    ∑ᶠ x : X, cartierWeilCycle X D x * cartierBranchCycle E x z =
      ∑ᶠ p : PrimeSpectrum (X.presheaf.stalk z),
        meromorphicFlagOrder (by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl) p f.val g.val := by
  classical
  let j := X.fromSpecStalk z
  let F := fun x : X ↦ cartierWeilCycle X D x * cartierBranchCycle E x z
  calc ∑ᶠ x : X, F x = ∑ᶠ x ∈ Set.range j, F x := by
         rw [finsum_mem_def]
         apply finsum_congr
         intro x
         by_cases h : x ∈ Set.range j
         · rw [Set.indicator_of_mem h]
         · rw [Set.indicator_of_notMem h]
           have hn : ¬x ⤳ z := by
             intro hs
             exact h (by change x ∈ Set.range (X.fromSpecStalk z); rw [Scheme.range_fromSpecStalk]; exact hs)
           exact mul_eq_zero_of_right _ (cartierBranchCycle_outside E x z hn)
       _ = ∑ᶠ p, F (j p) := finsum_mem_range j.isEmbedding.injective
       _ = _ := by
         apply finsum_congr
         intro p
         exact cartierBranch_product_flag D E z hz p (j p) rfl f g
           (hD _ (stalkPrime_generizes z p)) (hE _ (stalkPrime_generizes z p)) (hE _ (specializes_refl _)) (proper _)

/-- Pointwise geometric reciprocity: the two flags counted by restricted
Cartier divisors have the same total at every true codimension-two point. -/
theorem cartierBranch_finsum_comm_at (D E : cartierDivisors X) (z : X) (hz : coheight z = 2)
    (proper : ∀ x : X, coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    ∑ᶠ x : X, cartierWeilCycle X D x * cartierBranchCycle E x z =
      ∑ᶠ x : X, cartierWeilCycle X E x * cartierBranchCycle D x z := by
  obtain ⟨U,hU,f,hf⟩ := D.prop z
  obtain ⟨V,hV,g,hg⟩ := E.prop z
  have hf' (x : X) (h : x ⤳ z) := hf x (h.mem_open U.isOpen hU)
  have hg' (x : X) (h : x ⤳ z) := hg x (h.mem_open V.isOpen hV)
  rw [cartierBranch_finsum_at D E z hz f g hf' hg' proper,
    cartierBranch_finsum_at E D z hz g f hg' hf' (fun x hx ↦ (proper x hx).symm)]
  apply properMeromorphicFlagReciprocity _ _ _ f.ne_zero g.ne_zero
  intro p hp
  let x := X.fromSpecStalk z p
  let h := stalkPrime_generizes z p
  rcases proper x ((stalkFlag_coheight z p).trans hp) with hD | hE
  · exact Or.inl ((localFractionUnit_iff_geometric z p f).mpr ((QuotientGroup.eq_one_iff _).mp ((hf' x h).symm.trans hD)))
  · exact Or.inr ((localFractionUnit_iff_geometric z p g).mpr ((QuotientGroup.eq_one_iff _).mp ((hg' x h).symm.trans hE)))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
