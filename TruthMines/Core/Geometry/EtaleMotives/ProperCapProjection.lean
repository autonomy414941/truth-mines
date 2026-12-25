/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperPointClosureMap
public import TruthMines.Core.Geometry.EtaleMotives.FundamentalChowCap

/-! # The projection formula for an invertible sheaf and a proper morphism
Stacks Project, Lemma 42.26.4. The cap on cycles is taken with values
in the integral Chow group of the target, not an ungraded substitute. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {X Y A B : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
variable [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]

-- The dimension-p component of the actual first Chow class on an integral scheme.
private def component [IsIntegral X] (δ : CycleDimensionFunction X) (p : ℤ)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) : ChowGroup δ p :=
  if h : δ.dim (genericPoint X)-1 = p then h ▸ lineBundleChowClass δ hM else 0

private theorem component_congr [IsIntegral X] {δ ε : CycleDimensionFunction X} (e : δ = ε) (p : ℤ)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    (e ▸ component δ p hM) = component ε p hM := by subst ε; rfl

private theorem component_iso [IsIntegral X] (δ : CycleDimensionFunction X) (p : ℤ)
    {M N : X.Modules} (i : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    component δ p hM = component δ p hN := by
  unfold component
  split_ifs with e
  · rw [← lineBundleChowClass_iso δ i hM]
  · rfl

private theorem mk_cast_dimension {δ ε : CycleDimensionFunction X} (e : δ = ε) (p : ℤ)
    (a : degreeCycles δ p) :
    (e ▸ QuotientAddGroup.mk' (rationalEquivalences δ p) a) =
      QuotientAddGroup.mk' (rationalEquivalences ε p) ⟨a.val,e ▸ a.property⟩ := by subst ε; rfl

private theorem closed_eq_proper_cast (i : A ⟶ X) [IsClosedImmersion i] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (p : ℤ) (a : ChowGroup ((CycleDimensionFunction.ofField s).onClosed i) p) :
    closedChowPush i (.ofField s) p a = properChowPush i s p ((ofField_onClosed i s) ▸ a) := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  rw [mk_cast_dimension,properChowPush_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ b.val =
    AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim (CycleDimensionFunction.ofField s).dim b.val
  rw [← ofField_onClosed i s]
  exact (closedCyclePush_eq_extend i (CycleDimensionFunction.ofField s).dim b.val).symm

private theorem cap_eq_proper_component (W : IntegralSubscheme X) (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (p : ℤ)
    (hd : (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = p+1)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    W.capLineBundle (.ofField s) p hd hM =
      properChowPush W.inclusion s p
        (component (.ofField (W.inclusion ≫ s)) p (isRankOneSchemeModule_pullback W.inclusion hM)) := by
  let δ := (CycleDimensionFunction.ofField s).onClosed W.inclusion
  have h : δ.dim (genericPoint W.carrier)-1 = p := by change δ.dim _ = p+1 at hd; omega
  rw [← component_congr (ofField_onClosed W.inclusion s) p,← closed_eq_proper_cast]
  change _ = closedChowPush W.inclusion (.ofField s) p (component δ p _)
  simp only [component,dite_eq_left h]
  rfl

private theorem push_component_dominant [IsIntegral A] [IsIntegral B] (g : A ⟶ B)
    [IsProper g] [IsDominant g] (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : ℤ)
    (h : (CycleDimensionFunction.ofField (g ≫ s)).dim (genericPoint A) = p+1)
    {M : B.Modules} (hM : IsRankOneSchemeModule M) :
    properChowPush g s p (component (.ofField (g ≫ s)) p (isRankOneSchemeModule_pullback g hM)) =
      g.residueDegree (genericPoint A) • component (.ofField s) p hM := by
  have h' : (CycleDimensionFunction.ofField (g ≫ s)).dim (genericPoint A)-1 = p := by omega
  simp only [component,dite_eq_left h',proper_lineBundleChowClass g s p h' hM]
  split_ifs <;> simp

private theorem proper_square_component {i : A ⟶ X} {j : B ⟶ Y} {g : A ⟶ B} {f : X ⟶ Y}
    [IsProper i] [IsProper j] [IsProper g] [IsProper f] (H : g ≫ j = i ≫ f)
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : ℤ)
    (a : ChowGroup (.ofField (i ≫ f ≫ s)) p) :
    properChowPush f s p (properChowPush i (f ≫ s) p a) =
      properChowPush j s p (properChowPushOver g (j ≫ s) (i ≫ f ≫ s)
        (by simp only [← Category.assoc,H]) p a) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  have e : g ≫ j ≫ s = i ≫ f ≫ s := by simp only [← Category.assoc,H]
  have hr := nativePushHom_comp_ofField g j s c.val
  rw [ofField_congr e] at hr
  change overPush f s (overPush i (f ≫ s) c.val) =
    overPush j s (nativePushHom g (CycleDimensionFunction.ofField (i ≫ f ≫ s)).dim
      (CycleDimensionFunction.ofField (j ≫ s)).dim c.val)
  simp only [H] at hr
  exact (nativePushHom_comp_ofField i f s c.val).trans hr.symm

private theorem push_component_over [IsIntegral A] [IsIntegral B] (g : A ⟶ B)
    [IsProper g] [IsDominant g] (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : A ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : g ≫ s = t) (p : ℤ)
    (h : (CycleDimensionFunction.ofField t).dim (genericPoint A) = p+1)
    {M : B.Modules} (hM : IsRankOneSchemeModule M) :
    properChowPushOver g s t e p (component (.ofField t) p (isRankOneSchemeModule_pullback g hM)) =
      g.residueDegree (genericPoint A) • component (.ofField s) p hM := by
  subst t
  exact push_component_dominant g s p h hM

private theorem proper_cap_point (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) (x : X)
    (dx : (CycleDimensionFunction.ofField (f ≫ s)).dim x = p+1) :
    properChowPush f s p (lineBundleCapCycles (.ofField (f ≫ s)) p (isRankOneSchemeModule_pullback f hM)
      ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ x dx⟩) =
      f.residueDegree x • properChowPush (pointClosure Y (f x)).inclusion s p
        (component (.ofField ((pointClosure Y (f x)).inclusion ≫ s)) p
          (isRankOneSchemeModule_pullback (pointClosure Y (f x)).inclusion hM)) := by
  let W := pointClosure X x
  let V := pointClosure Y (f x)
  let i := W.inclusion
  let j := V.inclusion
  obtain ⟨g,hg,hproper,H⟩ := exists_proper_pointClosure_map f x
  let N := (Scheme.Modules.pullback j).obj M
  let hN := isRankOneSchemeModule_pullback j hM
  let t := i ≫ f ≫ s
  let e : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback f).obj M) ≅
          (Scheme.Modules.pullback g).obj N :=
    (Scheme.Modules.pullbackComp i f).app M ≪≫ (Scheme.Modules.pullbackCongr H.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp g j).app M).symm
  have dx' : (CycleDimensionFunction.ofField t).dim (genericPoint W.carrier) = p+1 := by
    rw [show CycleDimensionFunction.ofField t = _ from (ofField_onClosed i (f ≫ s)).symm]
    change (CycleDimensionFunction.ofField (f ≫ s)).dim (W.inclusion (genericPoint W.carrier)) = _
    rwa [pointClosure_generic]
  rw [lineBundleCapCycles_point,cap_eq_proper_component,proper_square_component H s p,
    component_iso (.ofField t) p e _ (isRankOneSchemeModule_pullback g hN),
    push_component_over g (j ≫ s) t _ p dx' hN,map_nsmul,residueDegree_pointClosure_map g H]
  exact dx

/-- An additive map out of the dimension-graded cycle group is determined by its integral point cycles. -/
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

/-- Direct image of the fundamental cycle of a reduced point closure. -/
theorem push_pointBasisOne (f : X ⟶ Y) [IsProper f] (δ : CycleDimensionFunction X)
    (ε : CycleDimensionFunction Y) (x : X) :
    nativePushHom f δ.dim ε.dim (pointBasisOne X x) =
      AlgebraicCycle.mapCoeff f δ.dim ε.dim x • pointBasisOne Y (f x) := by
  rw [nativePushHom_single,one_mul]
  change (cycleFiniteEquiv Y).symm _ = _ • (cycleFiniteEquiv Y).symm _
  rw [← map_nsmul]
  simp [Finsupp.smul_single]

/-- Stacks Project, Lemma 42.26.4 (over an arbitrary field). For every
proper map, every invertible sheaf and every integral graded cycle, pushing
after intersection with the pulled sheaf equals intersecting its push.
Both sides take values in the actual integral Chow group. -/
theorem proper_lineBundleCapCycles (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (properChowPush f s p).comp (lineBundleCapCycles (.ofField (f ≫ s)) p (isRankOneSchemeModule_pullback f hM)) =
    (lineBundleCapCycles (.ofField s) p hM).comp (gradedPush f (.ofField (f ≫ s)) (.ofField s) (p+1)) := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  apply degreeHom_ext_on_points
  intro x dx
  change δ.dim x = p+1 at dx
  let V := pointClosure Y (f x)
  let j := V.inclusion
  let a : degreeCycles δ (p+1) := ⟨pointBasisOne X x,pointBasisOne_mem_degree δ (p+1) x dx⟩
  have e := proper_cap_point f s p hM x dx
  simp only [AddMonoidHom.comp_apply]
  rw [e]
  have hc := push_pointBasisOne f δ ε x
  have hj : (CycleDimensionFunction.ofField (j ≫ s)).dim (genericPoint V.carrier) = ε.dim (f x) := by
    rw [← ofField_onClosed j s]
    exact congrArg ε.dim (pointClosure_generic (f x))
  by_cases hy : ε.dim (f x) = p+1
  · let b : degreeCycles ε (p+1) := ⟨pointBasisOne Y (f x),pointBasisOne_mem_degree ε (p+1) (f x) hy⟩
    have ec : gradedPush f δ ε (p+1) a = f.residueDegree x • b := by
      apply Subtype.ext
      change nativePushHom f δ.dim ε.dim (pointBasisOne X x) = f.residueDegree x • pointBasisOne Y (f x)
      simpa only [AlgebraicCycle.mapCoeff,dx,hy,ite_true] using hc
    change _ = lineBundleCapCycles ε p hM (gradedPush f δ ε (p+1) a)
    rw [ec,map_nsmul,lineBundleCapCycles_point,cap_eq_proper_component]
    exact hy
  · have he : δ.dim x ≠ ε.dim (f x) := fun t ↦ hy (t.symm.trans dx)
    have ec : gradedPush f δ ε (p+1) a = 0 := by
      apply Subtype.ext
      change nativePushHom f δ.dim ε.dim (pointBasisOne X x) = 0
      simpa only [AlgebraicCycle.mapCoeff,ite_eq_right he,zero_smul] using hc
    change _ = lineBundleCapCycles ε p hM (gradedPush f δ ε (p+1) a)
    have hd : (CycleDimensionFunction.ofField (j ≫ s)).dim (genericPoint V.carrier)-1 ≠ p := by omega
    dsimp only [j,V] at hd
    simp only [ec,map_zero,component,dite_eq_right hd,smul_zero]


/-- Over a field the cap of a point cycle is the ordinary proper pushforward
of the first class on its reduced closure, with its intrinsic field grading. -/
theorem field_cap_point (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : ℤ)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (x : X)
    (hx : (CycleDimensionFunction.ofField s).dim x = p+1) :
    let W := pointClosure X x
    let e : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier)-1 = p := by
      rw [← ofField_onClosed W.inclusion s]
      change (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier))-1 = _
      rw [pointClosure_generic,hx]; omega
    lineBundleCapCycles (.ofField s) p hM ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩ =
      properChowPush W.inclusion s p (e ▸ lineBundleChowClass (.ofField (W.inclusion ≫ s))
        (isRankOneSchemeModule_pullback W.inclusion hM)) := by
  dsimp only
  rw [lineBundleCapCycles_point _ _ _ hx,cap_eq_proper_component]
  unfold component
  split_ifs with e
  · rfl
  · exfalso; apply e
    rw [← ofField_onClosed (pointClosure X x).inclusion s]
    change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _))-1 = _
    rw [pointClosure_generic,hx]; omega

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
