/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.CartierIntersectionFlags
public import TruthMines.Core.Geometry.EtaleMotives.ChowCodimension
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveCartierMoving

/-! # Commutation and principal vanishing for properly meeting Cartier divisors -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

theorem cartierWeilCycle_support (D : cartierDivisors X) {x : X} (hx : cartierWeilCycle X D x ≠ 0) :
    coheight x = 1 ∧ D.val x ≠ 1 := by
  constructor
  · obtain ⟨U,hU,f,hf⟩ := D.prop x
    by_contra hc
    apply hx
    change (cartierGermOrder X x (D.val x)).toAdd = 0
    rw [hf x hU,cartierGermOrder_principal,X.ord_eq_zero_of_coheight_neq_one hc]
  · intro he
    apply hx
    change (cartierGermOrder X x (D.val x)).toAdd = 0
    rw [he,map_one]; rfl

def firstWeilCycle (δ : CycleDimensionFunction X) (D : cartierDivisors X) :
    degreeCycles δ ((δ.dim (genericPoint X) - 2)+1) :=
  ⟨cartierWeilCycle X D,by
    rw [show (δ.dim (genericPoint X)-2)+1 = δ.dim (genericPoint X)-1 by omega]
    exact cartierWeilCycle_mem X δ D⟩

theorem weilMeetsProperly (δ : CycleDimensionFunction X) (D E : cartierDivisors X)
    (h : ∀ x : X, coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    ∀ x, (firstWeilCycle δ D).val x ≠ 0 → E.val x = 1 := by
  intro x hx
  obtain ⟨hc,hn⟩ := cartierWeilCycle_support D hx
  exact (h x hc).resolve_left hn

/-- The actual integral intersection cycle of two Cartier divisors with no
common height-one component in their Cartier supports. -/
def properWeilProduct (δ : CycleDimensionFunction X) (D E : cartierDivisors X)
    (h : ∀ x : X, coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    degreeCycles δ (δ.dim (genericPoint X)-2) :=
  properCartierIntersection δ _ (firstWeilCycle δ D) E (weilMeetsProperly δ D E h)

/-- Commutativity is an equality of cycles over an arbitrary field, not
just an equality of classes after quotienting by rational equivalence. -/
theorem properWeilProduct_comm {K : Type u} [Field K] (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t]
    (D E : cartierDivisors X) (h : ∀ x : X, coheight x = 1 → D.val x = 1 ∨ E.val x = 1) :
    properWeilProduct (.ofField t) D E h = properWeilProduct (.ofField t) E D (fun x hx ↦ (h x hx).symm) := by
  let δ := CycleDimensionFunction.ofField t
  let d := genericFieldDimension t
  have hp : PureFieldDimension t d := by
    intro η
    have he : η.val = genericPoint X := by simpa [genericPoints_eq_singleton] using η.prop
    change δ.dim η.val = (d:ℤ)
    rw [he]; rfl
  apply Subtype.ext
  ext z
  by_cases hz : coheight z = 2
  · simp only [properWeilProduct,properCartierIntersection_coefficient]
    exact cartierBranch_finsum_comm_at D E z hz h
  · have hv (P : degreeCycles δ (δ.dim (genericPoint X)-2)) : P.val z = 0 := by
      by_contra hn
      exact hz ((mem_degreeCycles_iff_codimension t hp 2 P.val).mp P.prop z hn)
    exact (hv _).trans (hv _).symm

theorem properPrincipalPoint_zero (δ : CycleDimensionFunction X) (k : ℤ) (W : IntegralSubscheme X)
    (h : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1)
    (q : X.functionFieldˣ) (hq : (principalCartier X q).val (W.inclusion (genericPoint W.carrier)) = 1) :
    (QuotientAddGroup.mk' (rationalEquivalences δ k)) (W.properCartierCycle δ k h _ hq) = 0 := by
  let δW := δ.onClosed W.inclusion
  have hdeg : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k; omega
  subst k
  let u : stalkRationalUnits X (W.inclusion (genericPoint W.carrier)) :=
    ⟨q,(QuotientGroup.eq_one_iff _).mp hq⟩
  change closedChowPush W.inclusion δ _ (cartierChow W.carrier δW (.ofMul
    (cartierProperRestriction W.inclusion (principalCartier X q) _))) = 0
  rw [cartierProperRestriction_principal W.inclusion u,cartierChow_principal,map_zero]

theorem properPrincipalIntersection_zero (δ : CycleDimensionFunction X) (k : ℤ)
    (α : degreeCycles δ (k+1)) (q : X.functionFieldˣ)
    (hq : ∀ x, α.val x ≠ 0 → (principalCartier X q).val x = 1) :
    (QuotientAddGroup.mk' (rationalEquivalences δ k)) (properCartierIntersection δ k α (principalCartier X q) hq) = 0 := by
  classical
  simp only [properCartierIntersection,map_sum]
  apply Finset.sum_eq_zero
  intro x _
  unfold properCartierSummand
  rw [map_zsmul,properPrincipalPoint_zero,zsmul_zero]

/-- On an integral projective scheme, or on any integral scheme affine
over a projective spectrum, the cap of an actual invertible sheaf with a
full principal divisor is zero. This concerns arbitrary nonzero rational
functions, not merely regular sections or effective Cartier divisors. -/
theorem projective_lineBundleCap_principal {σ : Type*} {A : Type u} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (j : X ⟶ Proj 𝒜) [IsAffineHom j] {K : Type u} [Field K] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] {M : X.Modules} (hM : IsRankOneSchemeModule M) (q : X.functionFieldˣ) :
    lineBundleCapCycles (.ofField s) ((CycleDimensionFunction.ofField s).dim (genericPoint X)-2) hM
      (firstWeilCycle (.ofField s) (principalCartier X q)) = 0 := by
  let δ := CycleDimensionFunction.ofField s
  let e := pointFrame hM (genericPoint X)
  let P := principalCartier X q
  obtain ⟨r,hr⟩ := projective_cartier_moveApart 𝒜 j (frameSectionCartier hM e) P
  let E := frameSectionCartier hM e / principalCartier X r
  have hE : E = frameSectionCartier hM e * principalCartier X r⁻¹ := by rw [map_inv]; rfl
  have hPE (x : X) (hx : coheight x = 1) : P.val x = 1 ∨ E.val x = 1 := (hr x hx).symm
  have hc := properCartierIntersection_class δ _ (firstWeilCycle δ P) E (weilMeetsProperly δ P E hPE) hM e r⁻¹ hE
  rw [← hc]
  change (QuotientAddGroup.mk' _) (properWeilProduct δ P E hPE) = 0
  rw [properWeilProduct_comm s P E hPE]
  exact properPrincipalIntersection_zero δ _ (firstWeilCycle δ E) q _

end TruthMines.Core.Geometry.EtaleMotives
