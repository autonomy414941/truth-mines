/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChartSurjectivity

/-! # Closed/open localization for the intrinsic Chern power expansion -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
universe u
variable {k : Type u} [Field k] {Z U Y T P V : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian Y]
  [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian V]

private theorem push_closed_apply (i : Z ⟶ Y) [IsClosedImmersion i] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (d : ℤ) (a : Family (i ≫ s)) : push i s (i ≫ s) rfl a d = fieldClosedChowPush s i d (a d) := by
  change ChowPush.properChowPush i s d (a d) = _
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective _ (a d)
  rw [← hb]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim (CycleDimensionFunction.ofField s).dim b.val =
    cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ b.val
  have hd : (CycleDimensionFunction.ofField (i ≫ s)).dim = (CycleDimensionFunction.ofField s).dim ∘ i :=
    congrArg CycleDimensionFunction.dim (ofField_onClosed i s).symm
  rw [hd]; exact closedCyclePush_eq_extend i _ _

/-- Exact closed/open localization on the family of all integer Chow degrees. -/
theorem localization (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (i : Z ⟶ Y) [IsClosedImmersion i] (o : U ⟶ Y) [IsOpenImmersion o] (h : Set.range i = (Set.range o)ᶜ)
    (z : Z ⟶ Spec (.of k)) [LocallyOfFiniteType z] (ez : i ≫ s = z)
    (u : U ⟶ Spec (.of k)) [LocallyOfFiniteType u] (eu : o ≫ s = u) :
    Function.Exact (push i s z ez) (restrict o s u eu) ∧ Function.Surjective (restrict o s u eu) := by
  subst z; subst u
  have hh := chow_localization_over_field s i o h
  constructor
  · intro b; constructor
    · intro hb
      have H (p : ℤ) := (hh p).1 (b p)
      choose c hc using fun p ↦ (H p).mp ((restrict_apply o s p b).symm.trans (congrFun hb p))
      exact ⟨c,funext fun p ↦ (push_closed_apply i s p c).trans (hc p)⟩
    · rintro ⟨c,rfl⟩
      funext p; rw [restrict_apply,push_closed_apply]
      exact ((hh p).1 _).mpr ⟨c p,rfl⟩
  · intro c
    choose a ha using fun p ↦ (hh p).2 (c p)
    exact ⟨a,funext fun p ↦ (restrict_apply _ s _ _).trans (ha p)⟩

private def coord {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (f : A →+ B) :
    (Fin (n+1) → A) →+ (Fin (n+1) → B) where
  toFun a j := f (a j)
  map_zero' := funext fun _ ↦ map_zero f
  map_add' a b := funext fun j ↦ map_add f (a j) (b j)

theorem expansion_closed_open {π : T ⟶ Y} {i : Z ⟶ Y} {o : U ⟶ Y}
    {l : P ⟶ T} {q : P ⟶ Z} {b : V ⟶ T} {v : V ⟶ U}
    (C : IsPullback l q π i) (O : IsPullback b v π o)
    [IsProper π] [Flat π] [IsProper q] [Flat q] [IsProper v] [Flat v]
    [IsClosedImmersion i] [IsClosedImmersion l] [IsOpenImmersion o] [IsOpenImmersion b]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s] {r : ℕ} (hr : FibersOfPureDimension π r)
    {M : T.Modules} (hM : IsRankOneSchemeModule M) (hcomp : Set.range i = (Set.range o)ᶜ)
    (hq : FibersOfPureDimension q r) (hv : FibersOfPureDimension v r)
    (hZ : Function.Surjective (expansion q (i ≫ s) (q ≫ i ≫ s) rfl hq (isRankOneSchemeModule_pullback l hM)))
    (hU : Function.Surjective (expansion v (o ≫ s) (v ≫ o ≫ s) rfl hv (isRankOneSchemeModule_pullback b hM))) :
    Function.Surjective (expansion π s (π ≫ s) rfl hr hM) := by
  let R := restrict o s (o ≫ s) rfl
  let I := push i s (i ≫ s) rfl
  have el : l ≫ π ≫ s = q ≫ i ≫ s := C.w_assoc s
  have eb : b ≫ π ≫ s = v ≫ o ≫ s := O.w_assoc s
  have hc : Set.range l = (Set.range b)ᶜ := by rw [range_of_pullback_square C,range_of_pullback_square O,hcomp]; rfl
  have hbase := localization s i o hcomp _ rfl _ rfl
  have htop := localization (π ≫ s) l b hc _ el _ eb
  apply Columns.surj_closed_open _ _ _ (coord r R) _ (coord r I) _ _ _ _ htop.1 hU hZ
  · exact expansion_restrict O s _ rfl _ rfl _ eb rfl hr hv hM
  · exact expansion_push C s _ rfl _ rfl _ el rfl hr hq hM
  · intro a; choose x hx using fun j ↦ hbase.2 (a j)
    exact ⟨x,funext hx⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
