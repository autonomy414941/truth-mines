/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelopePointPair
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorClosedPush

/-! # Exact descent of dimension-graded cycles for an envelope

The lifts here are integer-linear maps on cycles, not asserted to preserve
rational equivalence. This distinction is essential for integral descent.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

private def transferPoints {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    (v : A → B) : AlgebraicCycle A ℤ →+ AlgebraicCycle B ℤ :=
  (cycleFiniteEquiv B).symm.toAddMonoidHom.comp ((Finsupp.mapDomain.addMonoidHom v).comp
    (cycleFiniteEquiv A).toAddMonoidHom)

private theorem transfer_single {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    (v : A → B) (a : A) (n : ℤ) :
    transferPoints v ((cycleFiniteEquiv A).symm (Finsupp.single a n)) =
      (cycleFiniteEquiv B).symm (Finsupp.single (v a) n) := by
  change (cycleFiniteEquiv B).symm (Finsupp.mapDomain v ((cycleFiniteEquiv A)
    ((cycleFiniteEquiv A).symm (Finsupp.single a n)))) = _
  rw [AddEquiv.apply_symm_apply,Finsupp.mapDomain_single]

private theorem transfer_graded {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    (v : A → B) (δ : CycleDimensionFunction A) (ε : CycleDimensionFunction B)
    (hv : ∀ x, ε.dim (v x) = δ.dim x) (k : ℤ) (a : degreeCycles δ k) :
    transferPoints v a.val ∈ degreeCycles ε k := by
  apply cycle_mem_of_pointBasisOne ((degreeCycles ε k).comap (transferPoints v)) a.val
  intro x hx
  change transferPoints v (pointBasisOne A x) ∈ degreeCycles ε k
  rw [show transferPoints v (pointBasisOne A x) = pointBasisOne B (v x) from transfer_single v x 1]
  exact pointBasisOne_mem_degree ε k _ ((hv x).trans ((mem_degreeCycles _ _ _).mp a.property x hx))

private theorem point_dimension_of_degree_one (f : Y ⟶ X) [LocallyOfFiniteType f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] {y : Y} (h : f.residueDegree y = 1) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim y = (CycleDimensionFunction.ofField s).dim (f y) := by
  by_contra hn
  have hc := field_mapCoeff_eq_residueDegree f s y
  simp [AlgebraicCycle.mapCoeff,hn,h] at hc

variable (f : Y ⟶ X) [IsProper f] (h : IsCompletelyDecomposed f)
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
variable [CompactSpace X] [CompactSpace Y]

private theorem split_push (a : AlgebraicCycle X ℤ) :
    nativePushHom f (.ofField (f ≫ s) : CycleDimensionFunction Y).dim
      (.ofField s : CycleDimensionFunction X).dim (transferPoints h.splitPoint a) = a := by
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg x n =>
    rw [transfer_single,nativePushHom_single,field_mapCoeff_eq_residueDegree,(h.splitPoint_spec x).2,
      (h.splitPoint_spec x).1,Nat.cast_one,mul_one]

include h in
/-- A Chow envelope is already surjective on integral cycles of every fixed dimension. -/
theorem envelope_gradedPush_surjective (k : ℤ) :
    Function.Surjective (gradedPush f (.ofField (f ≫ s)) (.ofField s) k) := by
  intro a
  have hd (x : X) : (CycleDimensionFunction.ofField (f ≫ s)).dim (h.splitPoint x) =
      (CycleDimensionFunction.ofField s).dim x := by
    rw [point_dimension_of_degree_one f s (h.splitPoint_spec x).2,(h.splitPoint_spec x).1]
  exact ⟨⟨_,transfer_graded h.splitPoint _ _ hd k a⟩,Subtype.ext (split_push f h s _)⟩

private def cechPoint (y : Y) : (pullback f f : Scheme.{u}) := (h.exists_cechPoint y).choose
omit [IsProper f] [CompactSpace X] [CompactSpace Y] in
private theorem cechPoint_spec (y : Y) :
    pullback.fst f f (cechPoint f h y) = y ∧
    (pullback.fst f f).residueDegree (cechPoint f h y) = 1 ∧
    pullback.snd f f (cechPoint f h y) = h.splitPoint (f y) ∧
    (pullback.snd f f).residueDegree (cechPoint f h y) = f.residueDegree y :=
  (h.exists_cechPoint y).choose_spec

omit [IsProper f] [LocallyOfFiniteType s] [CompactSpace X] [CompactSpace Y] in
private theorem square_over :
    pullback.snd f f ≫ f ≫ s = pullback.fst f f ≫ f ≫ s := by
  rw [← Category.assoc,← pullback.condition,Category.assoc]

variable [CompactSpace (pullback f f : Scheme.{u})]
omit [CompactSpace X] in
private theorem cech_fst_transfer (a : AlgebraicCycle Y ℤ) :
    nativePushHom (pullback.fst f f) (.ofField (pullback.fst f f ≫ f ≫ s) : CycleDimensionFunction _).dim
      (.ofField (f ≫ s) : CycleDimensionFunction _).dim (transferPoints (cechPoint f h) a) = a := by
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg y n =>
    obtain ⟨hp,hd,_,_⟩ := cechPoint_spec f h y
    rw [transfer_single,nativePushHom_single,field_mapCoeff_eq_residueDegree,hd,hp,Nat.cast_one,mul_one]

private theorem cech_snd_transfer (a : AlgebraicCycle Y ℤ) :
    nativePushHom (pullback.snd f f) (.ofField (pullback.fst f f ≫ f ≫ s) : CycleDimensionFunction _).dim
      (.ofField (f ≫ s) : CycleDimensionFunction _).dim (transferPoints (cechPoint f h) a) =
      transferPoints h.splitPoint (nativePushHom f (.ofField (f ≫ s) : CycleDimensionFunction _).dim
        (.ofField s : CycleDimensionFunction _).dim a) := by
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg y n =>
    obtain ⟨_,_,hp,hd⟩ := cechPoint_spec f h y
    rw [transfer_single,nativePushHom_single,nativePushHom_single,transfer_single,
      ← ofField_congr (square_over f s),field_mapCoeff_eq_residueDegree,
      field_mapCoeff_eq_residueDegree,hp,hd]

include h in
/-- The augmentation on actual cycles is exact integrally: any cycle pushing to
zero is a difference of the two pushes of one cycle on the actual fiber square. -/
theorem envelope_gradedPush_kernel_lift (k : ℤ)
    (a : degreeCycles (.ofField (f ≫ s)) k)
    (ha : gradedPush f _ (.ofField s) k a = 0) :
    ∃ b : degreeCycles (.ofField (pullback.fst f f ≫ f ≫ s)) k,
      gradedPush (pullback.fst f f) _ _ k b - gradedPush (pullback.snd f f) _ _ k b = a := by
  have hd (y : Y) : (CycleDimensionFunction.ofField (pullback.fst f f ≫ f ≫ s)).dim (cechPoint f h y) =
      (CycleDimensionFunction.ofField (f ≫ s)).dim y := by
    obtain ⟨hp,hp',_,_⟩ := cechPoint_spec f h y
    rw [point_dimension_of_degree_one (pullback.fst f f) (f ≫ s) hp',hp]
  refine ⟨⟨_,transfer_graded _ _ _ hd k a⟩,Subtype.ext ?_⟩
  change nativePushHom _ _ _ (transferPoints _ a.val) - nativePushHom _ _ _ (transferPoints _ a.val) = a.val
  rw [cech_fst_transfer,cech_snd_transfer]
  have hv := congrArg Subtype.val ha
  change nativePushHom f _ _ a.val = 0 at hv
  rw [hv,map_zero,sub_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
