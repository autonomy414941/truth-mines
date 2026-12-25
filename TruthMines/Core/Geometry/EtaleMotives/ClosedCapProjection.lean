/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.FundamentalChowCap

/-! # The first Chern cap and closed immersions

Extension by zero commutes with the cap of a pulled-back line bundle,
for every dimension function. On the two reduced representatives the
local equations are compared through the isomorphism of their stalks.
No descent of the cap to the source Chow group is assumed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X A B C : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian A]

private theorem cartier_order_iso (e : B ≅ C) [IsIntegral B] [IsIntegral C]
    [AlgebraicGeometry.IsNoetherian B] [AlgebraicGeometry.IsNoetherian C]
    (D : cartierDivisors C) (z : B) :
    cartierWeilCycle B (pullCartierDivisor e.hom (genericPoint_eq_of_isOpenImmersion e.hom) D) z =
      cartierWeilCycle C D (e.hom z) := by
  let g := e.hom
  let hη := genericPoint_eq_of_isOpenImmersion g
  obtain ⟨U,hz,q,hq⟩ := D.property (g z)
  change (cartierGermOrder B z (cartierGermPull g hη z (D.val (g z)))).toAdd =
    (cartierGermOrder C (g z) (D.val (g z))).toAdd
  rw [hq (g z) hz,cartierGermPull_principal,cartierGermOrder_principal,cartierGermOrder_principal]
  exact order_restrict_isoStalk g hη q.val z

private theorem cast_cartier {S : Scheme.{u}} [IsIntegral S] [AlgebraicGeometry.IsNoetherian S]
    (δ : CycleDimensionFunction S) (D : cartierDivisors S) {p : ℤ}
    (h : δ.dim (genericPoint S)-1 = p) :
    (h ▸ cartierChow S δ (.ofMul D)) =
      QuotientAddGroup.mk' (rationalEquivalences δ p)
        ⟨cartierWeilCycle S D,h ▸ cartierWeilCycle_mem S δ D⟩ := by
  subst p; rfl

private theorem cap_closed_representatives (i : A ⟶ X) [IsClosedImmersion i]
    (W : IntegralSubscheme A) (V : IntegralSubscheme X) (e : W.carrier ≅ V.carrier)
    (H : e.hom ≫ V.inclusion = W.inclusion ≫ i) (δ : CycleDimensionFunction X)
    (p : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (hw : (δ.onClosed i).dim (W.inclusion (genericPoint W.carrier)) = p+1)
    (hv : δ.dim (V.inclusion (genericPoint V.carrier)) = p+1) :
    V.capLineBundle δ p hv hM = closedChowPush i δ p
      (W.capLineBundle (δ.onClosed i) p hw (isRankOneSchemeModule_pullback i hM)) := by
  let δV := δ.onClosed V.inclusion
  let δW := (δ.onClosed i).onClosed W.inclusion
  have ev : δV.dim (genericPoint V.carrier)-1 = p := by
    change δ.dim (V.inclusion (genericPoint V.carrier)) - 1 = p
    omega
  have ew : δW.dim (genericPoint W.carrier)-1 = p := by
    change (δ.onClosed i).dim (W.inclusion (genericPoint W.carrier)) - 1 = p
    omega
  let hN := isRankOneSchemeModule_pullback V.inclusion hM
  let hL := isRankOneSchemeModule_pullback W.inclusion (isRankOneSchemeModule_pullback i hM)
  let hP := isRankOneSchemeModule_pullback e.hom hN
  let iso : (Scheme.Modules.pullback W.inclusion).obj ((Scheme.Modules.pullback i).obj M) ≅
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback V.inclusion).obj M) :=
    (Scheme.Modules.pullbackComp W.inclusion i).app M ≪≫ (Scheme.Modules.pullbackCongr H.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp e.hom V.inclusion).app M).symm
  let b := pointFrame hN (genericPoint V.carrier)
  let D := frameSectionCartier hN b
  let hη := genericPoint_eq_of_isOpenImmersion e.hom
  let E := pullCartierDivisor e.hom hη D
  have hr : lineBundleChowClass δW hL = cartierChow W.carrier δW (.ofMul E) := by
    rw [← lineBundleChowClass_iso δW iso hL]
    let t := pointFrame hP (genericPoint W.carrier)
    show lineBundleChowClass δW hP = _
    rw [lineBundleChowClass_eq_frame δW hP t]
    dsimp only [E,D]
    rw [pullCartierDivisor_frame e.hom hη hN b t,cartierChow_mul_principal]
  change closedChowPush V.inclusion δ p (ev ▸ lineBundleChowClass δV hN) =
    closedChowPush i δ p (closedChowPush W.inclusion (δ.onClosed i) p (ew ▸ lineBundleChowClass δW hL))
  rw [hr,lineBundleChowClass_eq_frame δV hN b,cast_cartier,cast_cartier]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  let iv : V.carrier ↪ X := ⟨V.inclusion,V.inclusion.isClosedEmbedding.injective⟩
  let iw : W.carrier ↪ A := ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
  let ii : A ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let ie : W.carrier ↪ V.carrier := ⟨e.hom,e.hom.isOpenEmbedding.injective⟩
  let a := cartierWeilCycle W.carrier E
  let c := cartierWeilCycle V.carrier D
  change cycleExtend iv c = cycleExtend ii (cycleExtend iw a)
  have hc : cycleExtend ie a = c := by
    ext y
    obtain ⟨z,rfl⟩ := e.hom.surjective y
    exact (cycleExtend_apply_image ie a z).trans (cartier_order_iso e D z)
  have hcomp : ie.trans iv = iw.trans ii := by
    ext z
    exact congrArg (fun m : W.carrier ⟶ X ↦ m z) H
  rw [← hc,cycleExtend_comp,cycleExtend_comp,hcomp]

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem closureIsoAt (W : IntegralSubscheme X) (y : X)
    (h : W.inclusion (genericPoint W.carrier) = y) :
    ∃ e : W.carrier ≅ (pointClosure X y).carrier, e.hom ≫ (pointClosure X y).inclusion = W.inclusion := by
  subst y
  exact ⟨pointClosureIso W,pointClosureIso_over W⟩

/-- An additive map out of the dimension-graded cycle group is determined by its point cycles. -/
theorem degreeHom_ext_on_points {G : Type*} [AddCommGroup G] (δ : CycleDimensionFunction X)
    (p : ℤ) (a b : degreeCycles δ p →+ G)
    (h : ∀ x : X, ∀ hx : δ.dim x = p,
      a ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩ =
      b ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩) : a = b := by
  ext c
  let H := (a-b).ker.map (degreeCycles δ p).subtype
  have hc : c.val ∈ H := cycle_mem_of_pointBasisOne H c.val (by
    intro x hx
    have hd := (mem_degreeCycles _ _ _).mp c.property x hx
    refine ⟨⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hd⟩,?_,rfl⟩
    exact sub_eq_zero.mpr (h x hd))
  obtain ⟨v,hv,he⟩ := hc
  have e : v = c := Subtype.ext he
  exact sub_eq_zero.mp (show a c - b c = 0 from e ▸ hv)

/-- The first Chern cap commutes with closed pushforward, before descending
the source cycles modulo rational equivalence. -/
theorem lineBundleCapCycles_closedGradedPush (i : A ⟶ X) [IsClosedImmersion i]
    (δ : CycleDimensionFunction X) (p : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (a : degreeCycles (δ.onClosed i) (p+1)) :
    lineBundleCapCycles δ p hM (closedGradedPush i δ (p+1) a) =
      closedChowPush i δ p (lineBundleCapCycles (δ.onClosed i) p (isRankOneSchemeModule_pullback i hM) a) := by
  let l := (lineBundleCapCycles δ p hM).comp (closedGradedPush i δ (p+1))
  let r := (closedChowPush i δ p).comp (lineBundleCapCycles (δ.onClosed i) p (isRankOneSchemeModule_pullback i hM))
  suffices e : l = r from DFunLike.congr_fun e a
  apply degreeHom_ext_on_points
  intro x hx
  let W := pointClosure A x
  let V := pointClosure X (i x)
  have hh : (W.compClosed i).inclusion (genericPoint (W.compClosed i).carrier) = i x :=
    congrArg i (pointClosure_generic x)
  obtain ⟨e,he⟩ := closureIsoAt (W.compClosed i) (i x) hh
  have hix : δ.dim (i x) = p+1 := hx
  let b : degreeCycles (δ.onClosed i) (p+1) := ⟨pointBasisOne A x,pointBasisOne_mem_degree _ _ x hx⟩
  let c : degreeCycles δ (p+1) := ⟨pointBasisOne X (i x),pointBasisOne_mem_degree _ _ _ hix⟩
  have hbc : closedGradedPush i δ (p+1) b = c := by
    apply Subtype.ext
    apply (cycleFiniteEquiv X).injective
    simp [b,c,closedGradedPush,extendGraded,cycleExtend,pointBasisOne,Finsupp.mapDomain_single]
  change lineBundleCapCycles δ p hM (closedGradedPush i δ (p+1) b) = closedChowPush i δ p
    (lineBundleCapCycles (δ.onClosed i) p (isRankOneSchemeModule_pullback i hM) b)
  rw [hbc,lineBundleCapCycles_point δ p (i x) hix,lineBundleCapCycles_point (δ.onClosed i) p x hx]
  exact cap_closed_representatives i W V e he δ p hM _ _

end TruthMines.Core.Geometry.EtaleMotives
