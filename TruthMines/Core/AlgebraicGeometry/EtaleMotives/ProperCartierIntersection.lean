/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleCapCycles

/-! # Cartier intersections of properly meeting cycles
A component contributes the actual associated Weil cycle of the restricted
Cartier divisor, including its coefficients on nonnormal components. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Proper Cartier intersection on a single integral subscheme. -/
def IntegralSubscheme.properCartierCycle (W : IntegralSubscheme X) (δ : CycleDimensionFunction X)
    (k : ℤ) (h : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1)
    (D : cartierDivisors X) (hD : D.val (W.inclusion (genericPoint W.carrier)) = 1) :
    degreeCycles δ k := by
  let δW := δ.onClosed W.inclusion
  have hdeg : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k
    omega
  exact closedGradedPush W.inclusion δ k
    (hdeg ▸ cartierGradedCycle W.carrier δW (.ofMul (cartierProperRestriction W.inclusion D hD)))

theorem IntegralSubscheme.properCartierCycle_class (W : IntegralSubscheme X)
    (δ : CycleDimensionFunction X) (k : ℤ) (h : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1)
    (D : cartierDivisors X) (hD : D.val (W.inclusion (genericPoint W.carrier)) = 1)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (e : RationalFrame M) (q : X.functionFieldˣ)
    (hq : D = frameSectionCartier hM e * principalCartier X q) :
    (QuotientAddGroup.mk' _) (W.properCartierCycle δ k h D hD) = W.capLineBundle δ k h hM := by
  let δW := δ.onClosed W.inclusion
  have hdeg : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k
    omega
  subst k
  unfold IntegralSubscheme.properCartierCycle IntegralSubscheme.capLineBundle
  change closedChowPush W.inclusion δ _ (cartierChow W.carrier δW (.ofMul _)) = _
  rw [cartierChow_properRestriction_bundle W.inclusion δW hM D hD e q hq]

theorem cartierGerm_one_of_point_eq (D : cartierDivisors X) {x y : X} (h : x = y) (hy : D.val y = 1) :
    D.val x = 1 := by cases h; exact hy

def properCartierSummand (δ : CycleDimensionFunction X) (k : ℤ) (α : degreeCycles δ (k+1))
    (D : cartierDivisors X) (hD : ∀ x, α.val x ≠ 0 → D.val x = 1)
    (x : ((cycleFiniteEquiv X) α.val).support) : degreeCycles δ k :=
  let hx : α.val x.val ≠ 0 := Finsupp.mem_support_iff.mp x.prop
  α.val x.val • (pointClosure X x.val).properCartierCycle δ k
    (by rw [pointClosure_generic]; exact (mem_degreeCycles _ _ _).mp α.prop x.val hx)
    D (cartierGerm_one_of_point_eq D (pointClosure_generic x.val) (hD x.val hx))

/-- Intersect a given cycle with a properly meeting Cartier divisor. Only the
components in the support are used; no restriction of a rational function
at a pole or an identically zero restriction is artificially assigned. -/
def properCartierIntersection (δ : CycleDimensionFunction X) (k : ℤ) (α : degreeCycles δ (k+1))
    (D : cartierDivisors X) (hD : ∀ x, α.val x ≠ 0 → D.val x = 1) : degreeCycles δ k :=
  ((cycleFiniteEquiv X α.val).support.attach).sum (properCartierSummand δ k α D hD)

theorem properCartierIntersection_class (δ : CycleDimensionFunction X) (k : ℤ)
    (α : degreeCycles δ (k+1)) (D : cartierDivisors X) (hD : ∀ x, α.val x ≠ 0 → D.val x = 1)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (e : RationalFrame M) (q : X.functionFieldˣ)
    (hq : D = frameSectionCartier hM e * principalCartier X q) :
    (QuotientAddGroup.mk' _) (properCartierIntersection δ k α D hD) = lineBundleCapCycles δ k hM α := by
  classical
  simp only [properCartierIntersection,properCartierSummand,map_sum,map_zsmul,lineBundleCapCycles,
    extendPointCycles,AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,Finsupp.liftAddHom_apply,
    Finsupp.sum,zmultiplesHom_apply]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro x hx
  have ha : α.val x.val ≠ 0 := Finsupp.mem_support_iff.mp x.prop
  rw [dif_pos ((mem_degreeCycles _ _ _).mp α.prop x.val ha)]
  exact congrArg (_ • ·) ((pointClosure X x.val).properCartierCycle_class δ k _ D _ hM e q hq)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
