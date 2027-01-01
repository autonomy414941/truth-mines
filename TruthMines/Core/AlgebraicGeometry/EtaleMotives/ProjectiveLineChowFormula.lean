/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineSpaceChowHomotopy

/-! # The integral Chow groups of the relative projective line

The two summands are geometric: pushforward from a rational marked section
and flat pullback along the projective-line projection. -/
open _root_.AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (n : Type u) [Unique n] [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)]

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)] in
private theorem affineOver_degree (b : Bool) (z : 𝔸(n; X)) :
    (CycleDimensionFunction.ofField (overBase s)).dim (affineChartOver K n s (!b) z) =
      (CycleDimensionFunction.ofField ((𝔸(n; X) ↘ X) ≫ s)).dim z := by
  let j := affineChartOver K n s (!b)
  have et : j ≫ overBase s = (𝔸(n; X) ↘ X) ≫ s := by
    change j ≫ projection K s ≫ s = _
    rw [← Category.assoc,affineChartOver_projection]
  exact congrArg (fun d : CycleDimensionFunction 𝔸(n; X) ↦ d.dim z)
    ((ofField_onOpen j (overBase s)).trans (ofField_congr et))

private def chartRestrict (b : Bool) (k : ℤ) := openChowRestrictCompatible (affineChartOver K n s (!b))
  (.ofField (overBase s)) (.ofField ((𝔸(n; X) ↘ X) ≫ s)) k (affineOver_degree s n b)

private theorem restrict_pull (b : Bool) (k : ℤ) (a : ChowGroup (.ofField s) k) :
    chartRestrict s n b (k+1) (cylinderPull s k a) =
      chowFlatPull (𝔸(n; X) ↘ X) s (affineLine_pureOne n X) k a := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  let j := affineChartOver K n s (!b)
  let q := projection K s
  let p := 𝔸(n; X) ↘ X
  have he (u : 𝔸(n; X) ⟶ X) [LocallyOfFiniteType u] [QuasiCompact u] (hu : u = p) :
      fiberPullCycle u c.val = fiberPullCycle p c.val := by subst u; rfl
  have h := (fiberPullCycle_comp j q c.val).symm.trans (he _ (affineChartOver_projection K n s (!b)))
  ext x
  exact (fiberPullCycle_apply_open j _ x).symm.trans (congrArg (fun a : AlgebraicCycle 𝔸(n; X) ℤ ↦ a x) h)

private theorem chartExact (b : Bool) (k : ℤ) :
    Function.Exact (markedPush s b k) (chartRestrict s n b k) := by
  let m := marked K s b
  let j := affineChartOver K n s (!b)
  let t := overBase s
  have hm (x : X) : (CycleDimensionFunction.ofField t).dim (m x) = (CycleDimensionFunction.ofField s).dim x :=
    congrArg (fun d : CycleDimensionFunction X ↦ d.dim x) ((ofField_onClosed m t).trans (ofField_congr (marked_overBase s b)))
  have H := (chow_localization_compatible m j (marked_affineChartOver_complement K n s b)
    (.ofField t) k (.ofField s) (.ofField ((𝔸(n; X) ↘ X) ≫ s)) hm (affineOver_degree s n b)).1
  have E : closedChowPushCompatible m (.ofField s) (.ofField t) k hm = markedPush s b k := by
    apply ChowGroup.hom_ext
    intro c
    exact (markedPush_mk_of_cycle s b k c _ rfl).symm
  rwa [E] at H

/-- The direct sum map for the actual constant projective-line bundle. -/
def chowSplitMap (b : Bool) (k : ℤ) :
    ChowGroup (.ofField s) (k+1) × ChowGroup (.ofField s) k →+ ChowGroup (.ofField (overBase s)) (k+1) where
  toFun a := markedPush s b (k+1) a.1 + cylinderPull s k a.2
  map_zero' := by simp
  map_add' a c := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

include n in
theorem chowSplitMap_bijective (b : Bool) [IsSeparated s] (k : ℤ) :
    Function.Bijective (chowSplitMap s b k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change markedPush s b (k+1) u + cylinderPull s k v = 0 at h
    have hcut := chartExact s n b (k+1)
    have hzero : chartRestrict s n b (k+1) (markedPush s b (k+1) u) = 0 :=
      (hcut _).mpr ⟨u,rfl⟩
    have hv := congrArg (chartRestrict s n b (k+1)) h
    rw [map_add,hzero,zero_add,restrict_pull,map_zero] at hv
    have hv' : v = 0 := (chowAffineLinePull_injective n s k) (hv.trans (map_zero _).symm)
    subst v
    rw [map_zero,add_zero] at h
    have hu := project_markedPush s b (k+1) u
    rw [h,map_zero] at hu
    exact Prod.ext hu.symm rfl
  · intro a
    obtain ⟨v,hv⟩ := chowAffineLinePull_surjective n s k (chartRestrict s n b (k+1) a)
    have hz : chartRestrict s n b (k+1) (a - cylinderPull s k v) = 0 := by
      rw [map_sub,restrict_pull,hv,sub_self]
    obtain ⟨u,hu⟩ := (chartExact s n b (k+1) _).mp hz
    exact ⟨(u,v),by change markedPush s b (k+1) u + _ = _; rw [hu,sub_add_cancel]⟩

/-- The projective bundle formula for the genuine product with the
projective line. Either rational chart origin may be used. -/
def projectiveLineChowEquiv (b : Bool) [IsSeparated s] (k : ℤ) :
    ChowGroup (.ofField s) (k+1) × ChowGroup (.ofField s) k ≃+ ChowGroup (.ofField (overBase s)) (k+1) := by
  haveI := noetherian_affineSpace PUnit.{u+1} X
  exact AddEquiv.ofBijective _ (chowSplitMap_bijective s PUnit.{u+1} b k)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
