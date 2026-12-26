/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalCycles

/-! # Descent of the exceptional kernel on integral Chow groups

Rational relations are lifted integrally by a proper envelope. The open
isomorphism and the closed fibre square are used at the cycle level, where
restriction of coefficients makes sense even at a singular closed center. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives TruthMines.Core.Geometry.EtaleMotives.ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {K : Type u} [Field K] {X B Z E U V : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian B]
  [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian E]
  [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
variable (b : B ⟶ X) [IsProper b] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : E ⟶ B) [IsClosedImmersion j] (g : E ⟶ Z) [IsProper g]
    (sq : IsPullback j g b i) (u : U ⟶ X) [IsOpenImmersion u] (v : V ⟶ B) [IsOpenImmersion v]
    (w : V ⟶ U) [IsIso w] (off : IsPullback v w b u) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include off in
theorem exceptional_chow_of_kernel (hb : IsCompletelyDecomposed b)
    (cover : Set.range i = (Set.range u)ᶜ) (p : ℤ)
    (a : ChowGroup (.ofField (b ≫ s)) p) (ha : properChowPush b s p a = 0) :
    let e : g ≫ i ≫ s = j ≫ b ≫ s := by simp only [← Category.assoc,sq.w]
    ∃ y : ChowGroup (.ofField (j ≫ b ≫ s)) p,
      properChowPush j (b ≫ s) p y = a ∧ properChowPushOver g (i ≫ s) _ e p y = 0 := by
  intro e
  obtain ⟨cc,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  have hrel : gradedPush b _ (.ofField s) p cc ∈ rationalEquivalences (.ofField s) p :=
    (QuotientAddGroup.eq_zero_iff _).mp ha
  obtain ⟨rr,hrr,eqrr⟩ := envelope_lifts_relations b hb s p hrel
  let aa := cc - rr
  have hz : overPush b s aa.val = 0 := by
    have hs : gradedPush b _ (.ofField s) p aa = 0 := by rw [show aa=cc-rr from rfl,map_sub,eqrr,sub_self]
    exact congrArg Subtype.val hs
  obtain ⟨ej,eg⟩ := exceptional_cycle_of_kernel b i j g sq u v w off s cover aa.val hz
  let inj : E ↪ B := ⟨j,j.isClosedEmbedding.injective⟩
  let z : degreeCycles (.ofField (j ≫ b ≫ s)) p :=
    ⟨cycleRestrict inj aa.val,fun x hx ↦ by rw [← ofField_onClosed]; exact aa.property hx⟩
  refine ⟨QuotientAddGroup.mk' _ z,?_,?_⟩
  · have hj : gradedPush j _ (.ofField (b ≫ s)) p z = aa := by
      apply Subtype.ext
      change AlgebraicCycle.map j (CycleDimensionFunction.ofField (j ≫ b ≫ s)).dim
        (CycleDimensionFunction.ofField (b ≫ s)).dim (cycleRestrict inj aa.val) = aa.val
      rw [← ofField_onClosed j (b ≫ s)]
      exact (closedCyclePush_eq_extend j (CycleDimensionFunction.ofField (b ≫ s)).dim (cycleRestrict inj aa.val)).trans ej
    rw [properChowPush_mk,hj]
    change QuotientAddGroup.mk' _ (cc-rr) = _
    have hr : (QuotientAddGroup.mk' (rationalEquivalences (.ofField (b ≫ s)) p)) rr = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hrr
    rw [map_sub,hr,sub_zero]
  · change QuotientAddGroup.mk' _ (gradedPush g _ (.ofField (i ≫ s)) p z) = 0
    have hg : gradedPush g _ (.ofField (i ≫ s)) p z = 0 := by
      apply Subtype.ext
      change nativePushHom g (CycleDimensionFunction.ofField (j ≫ b ≫ s)).dim
        (CycleDimensionFunction.ofField (i ≫ s)).dim (cycleRestrict inj aa.val) = 0
      rw [← ofField_congr e]
      exact eg
    rw [hg,map_zero]

end TruthMines.Core.AlgebraicGeometry.Blowup
end
