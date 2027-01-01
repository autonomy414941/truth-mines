module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FactorialPicardChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalRationalRegular

/-! # The converse Picard--Weil criterion for local factoriality
On a normal integral Noetherian scheme, surjectivity of the canonical
Picard-to-divisor-class map makes every prime divisor cut out by a
single equation near each point. Hence every height-one prime in
each actual local ring is principal. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order IsLocalRing
open scoped Classical
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (δ : CycleDimensionFunction X)
variable (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

include hn in
/-- On a normal affine chart, a rational function of order one at
the marked prime divisor and zero at the other prime divisors
generates the actual prime ideal. -/
theorem principal_of_divisor_equation {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (y : U) (hy : coheight y.val = 1) (q : X.functionFieldˣ)
    (hq : ∀ z ∈ U, coheight z = 1 → X.ord q.val z = if y.val = z then 1 else 0) :
    ∃ a : Γ(X,U), (hU.primeIdealOf y).asIdeal = Ideal.span {a} := by
  classical
  obtain ⟨a,ha⟩ := affineRegular_of_ord_nonneg hn U hU q.val q.ne_zero (by
    intro z hz hd
    rw [hq z hz hd]
    split <;> norm_num)
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact q.ne_zero ha.symm
  have hay : X.ord (X.germToFunctionField U a) y = 1 := by
    rw [ha,hq y y.prop hy,if_pos rfl]
  refine ⟨a,le_antisymm ?_ ?_⟩
  · intro b hb
    by_cases h0 : b = 0
    · rw [h0]; exact (Ideal.span {a}).zero_mem
    have hby : 1 ≤ X.ord (X.germToFunctionField U b) y := by
      have hh := regular_ord_nonneg b h0 y.prop hy
      have hz : X.ord (X.germToFunctionField U b) y ≠ 0 := by
        intro h
        exact (mem_nonunits_iff.mp ((affinePrime_mem_iff hU y b).1 hb))
          ((regular_ord_zero_iff hn b h0 y.prop hy).1 h)
      omega
    let F := X.germToFunctionField U
    have hF : F b ≠ 0 := (map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 h0
    let r := F b / q.val
    have hr : r ≠ 0 := div_ne_zero hF q.ne_zero
    obtain ⟨c,hc⟩ := affineRegular_of_ord_nonneg hn U hU r hr (by
      intro z hz hd
      have hmul : r * q.val = F b := div_mul_cancel₀ _ q.ne_zero
      have h := congrArg (fun x : X.functionField => X.ord x z) hmul
      rw [X.ord_mul hr q.ne_zero,hq z hz hd] at h
      change X.ord r z + (if y.val = z then 1 else 0) = X.ord (X.germToFunctionField U b) z at h
      by_cases e : y.val = z
      · subst z
        rw [if_pos rfl] at h
        omega
      · rw [if_neg e] at h
        have H := regular_ord_nonneg b h0 hz hd
        omega)
    rw [Ideal.mem_span_singleton]
    refine ⟨c, X.germToFunctionField_injective U ?_⟩
    rw [map_mul,ha,hc]
    exact (mul_comm q.val r).trans (div_mul_cancel₀ _ q.ne_zero) |>.symm
  · apply Ideal.span_le.mpr
    intro z hz
    have he : z = a := Set.mem_singleton_iff.mp hz
    subst z
    exact (affinePrime_mem_iff hU y a).2 (mem_nonunits_iff.mpr (by
      intro hu
      have h := (regular_ord_zero_iff hn a ha0 y.prop hy).2 hu
      omega))

variable (hsurj : Function.Surjective (picardChowHom δ))

include hn hsurj in
/-- Every height-one point is principal on a basic-open neighborhood
of a specialization, within any prescribed affine chart. -/
theorem primeEquation_of_picard_surjective
    {U : X.Opens} (hU : IsAffineOpen U) (x y : U) (hy : coheight y.val = 1)
    (hyx : y.val ⤳ x.val) :
    ∃ s : Γ(X,U), ∃ hx : x.val ∈ X.basicOpen s,
      ∃ hy' : y.val ∈ X.basicOpen s,
        (((hU.basicOpen s).primeIdealOf ⟨y.val,hy'⟩).asIdeal).IsPrincipal := by
  classical
  have hd := δ.step (codimensionOne_covBy_generic hy)
  have hdy : δ.dim y.val = δ.dim (genericPoint X)-1 := by omega
  let b : degreeCycles δ (δ.dim (genericPoint X)-1) :=
    ⟨pointBasisOne X y.val,pointBasisOne_mem_degree δ _ _ hdy⟩
  let F := QuotientAddGroup.mk' (rationalEquivalences δ (δ.dim (genericPoint X)-1))
  obtain ⟨L,hL⟩ := hsurj (F b)
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf L
  let hM := (locallyInhabited_frame_iff_scheme M.1).1 M.2
  let f := pointFrame hM (genericPoint X)
  let c := cartierGradedCycle X δ (.ofMul (frameSectionCartier hM f))
  change lineBundleChowClass δ hM = F b at hL
  rw [lineBundleChowClass_eq_frame δ hM f] at hL
  change F c = F b at hL
  have hz : c-b ∈ rationalEquivalences δ (δ.dim (genericPoint X)-1) := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    change F (c-b) = 0
    rw [map_sub,hL,sub_self]
  rw [rationalEquivalences_top_sub_one] at hz
  obtain ⟨u,hu⟩ := hz
  have hdiv : cartierWeilCycle X (frameSectionCartier hM f) - pointBasisOne X y.val =
      principalCycle u.toMul.val := by
    exact (congrArg Subtype.val hu).symm.trans (principalGradedHom_val δ u.toMul)
  let e := pointFrame hM x.val
  obtain ⟨s,hs,hxs⟩ := hU.exists_basicOpen_le
    (⟨x.val,mem_pointFrame hM x.val⟩ : e.U) x.prop
  let V := X.basicOpen s
  have hys := hyx.mem_open V.isOpen hxs
  letI : Nonempty V := ⟨⟨x.val,hxs⟩⟩
  let q := rationalFrameRatio e f * u.toMul⁻¹
  have hq (z : X) (hz : z ∈ V) (hdz : coheight z = 1) :
      X.ord q.val z = if y.val = z then 1 else 0 := by
    have H := congrArg (fun a : AlgebraicCycle X ℤ => a z) hdiv
    change cartierOrder X (frameSectionCartier hM f) z - pointBasisOne X y.val z =
      X.ord u.toMul.val z at H
    rw [cartierOrder, frameSectionCartier_eval hM e f (hs hz),
      cartierGermOrder_principal,pointBasisOne_apply] at H
    have h1 := X.ord_mul (x := z) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h1
    have hInv := X.ord_mul (x := z) u.toMul.ne_zero (u.toMul⁻¹).ne_zero
    rw [← Units.val_mul,mul_inv_cancel] at hInv
    change X.ord 1 z = _ at hInv
    change X.ord ((rationalFrameRatio e f * u.toMul⁻¹).val) z = _
    rw [Units.val_mul,X.ord_mul (rationalFrameRatio e f).ne_zero (u.toMul⁻¹).ne_zero]
    omega
  obtain ⟨a,ha⟩ := principal_of_divisor_equation hn (hU.basicOpen s) ⟨y.val,hys⟩ hy q hq
  exact ⟨s,hxs,hys,⟨a,ha⟩⟩

include hn hsurj in
/-- The converse to the factorial Picard--Chow isomorphism:
normality and surjectivity imply local unique factorization. -/
theorem factorial_of_picard_surjective (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro P hP hp
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  let R := Γ(X,U)
  let S := X.presheaf.stalk x
  let b : U := ⟨x,hx⟩
  let Q := (hU.primeIdealOf b).asIdeal
  letI : Algebra R S := TopCat.Presheaf.algebra_section_stalk X.presheaf b
  letI : IsLocalization.AtPrime S Q := hU.isLocalization_stalk b
  let p := P.under R
  letI : p.IsPrime := Ideal.comap_isPrime _ _
  have hPp : p.height = 1 := (IsLocalization.height_under Q.primeCompl P).trans hp
  have hpQ : p ≤ Q := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal S Q]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hP.ne_top)
  let t : PrimeSpectrum R := ⟨p,inferInstance⟩
  let y : U := hU.isoSpec.inv t
  have hyt : hU.primeIdealOf y = t := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf]
    rfl
  have hdy : coheight y.val = 1 := (affinePrime_height U hU t).symm.trans hPp
  have hs : t ⤳ hU.primeIdealOf b := (PrimeSpectrum.le_iff_specializes _ _).1 hpQ
  have hyx : y.val ⤳ x := by
    have h := hs.map hU.fromSpec.continuous
    rw [hU.fromSpec_primeIdealOf] at h
    exact h
  obtain ⟨s,hxs,hys,hprincipal⟩ := primeEquation_of_picard_surjective δ hn hsurj hU b y hdy hyx
  let V := X.basicOpen s
  let f := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  let J := ((hU.basicOpen s).primeIdealOf ⟨y.val,hys⟩).asIdeal
  have hJ : p.map f = J := by
    have E := affinePrime_map_basicOpen hU s y hys
    rw [hyt] at E
    exact E
  have hmap : J.map (X.presheaf.germ V x hxs).hom = P := by
    rw [← hJ,Ideal.map_map]
    have E : (X.presheaf.germ V x hxs).hom.comp f = algebraMap R S := by
      ext a
      exact X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le s)) x hxs a
    rw [E]
    exact IsLocalization.map_under Q.primeCompl S P
  rw [← hmap]
  letI : J.IsPrincipal := hprincipal
  infer_instance

/-- Stacks, Lemma 31.28.7, both directions for the genuine
codimension-one integral Chow group. -/
theorem factorial_iff_normal_picard_surjective :
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) ↔
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      Function.Surjective (picardChowHom δ) := by
  refine ⟨fun h => ⟨fun x => by letI := h x; infer_instance,picardChowHom_surjective δ h⟩,?_⟩
  exact fun h x => factorial_of_picard_surjective δ h.1 h.2 x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
